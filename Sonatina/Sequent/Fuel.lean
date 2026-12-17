import Sonatina.Sequent.Rel

/-!
# Executable loop semantics

Fuel bounds nesting of loop steps. A continuation after a successful bind can
reuse the same budget. Stability ensures these two successes can always share
one budget when comparing their possible outcomes. Without this erased proof,
a computation succeeding only at even budgets could fail to compose with
one succeeding only at odd budgets.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p e v r err

namespace Sonatina.Sequent
open Prelude Relational

variable {R : Type r} {E : Type err} {A B X Y : Type v}

namespace Fuel

/-- A partial result computable at finite depth. More fuel preserves success. -/
structure Run (R : Type r) (E : Type err) (X : Type v) where
  run : R → Nat → Option (Out R E X)
  stable : ∀ {s n k out}, n ≤ k → run s n = some out → run s k = some out

instance : CoeFun (Run R E X) (fun _ => R → Nat → Option (Out R E X)) := ⟨Run.run⟩

def ret (x : X) : Run R E X where
  run s _ := some (.inr (x, s))
  stable _ h := h

def resume (k : X → Run R E Y) : Out R E X → Nat → Option (Out R E Y)
  | .inl e, _ => some (.inl e)
  | .inr (x, t), n => k x t n

private theorem resumeStable (k : X → Run R E Y) (w : Out R E X) {n j out}
    (le : n ≤ j) (ok : resume k w n = some out) : resume k w j = some out := by
  cases w with
  | inl _ => exact ok
  | inr w => exact (k w.1).stable le ok

def bind (c : Run R E X) (k : X → Run R E Y) : Run R E Y where
  run s n := (c s n).bind (fun w => resume k w n)
  stable := by
    intro s n j out le h
    cases h₁ : c s n with
    | none => rw [h₁] at h; cases h
    | some w =>
      rw [h₁] at h
      rw [c.stable le h₁]
      exact resumeStable k w le h

def request (step : R → Out R E X) (k : X → Run R E Y) : Run R E Y where
  run s := resume k (step s)
  stable := fun {s} => resumeStable k (step s)

def iterate (f : A → Run R E (A ⊕ B)) (a : A) (s : R) : Nat → Option (Out R E B)
  | 0 => none
  | n + 1 => match f a s n with
    | none => none
    | some (.inl e) => some (.inl e)
    | some (.inr (.inr b, t)) => some (.inr (b, t))
    | some (.inr (.inl a', t)) => iterate f a' t n

def iter (f : A → Run R E (A ⊕ B)) (a : A) : Run R E B where
  run := iterate f a
  stable := by
    intro s n k out le h
    induction n generalizing a s k with
    | zero => cases h
    | succ n ih =>
      cases k with
      | zero => exact False.elim (Nat.not_succ_le_zero n le)
      | succ k =>
        have le' := Nat.le_of_succ_le_succ le
        rw [iterate] at h
        rw [iterate]
        cases hs : f a s n with
        | none => rw [hs] at h; cases h
        | some mid =>
          rw [hs] at h
          rw [(f a).stable le' hs]
          cases mid with
          | inl _ => exact h
          | inr v =>
            cases v with
            | mk x t =>
              cases x with
              | inr _ => exact h
              | inl a' => exact ih a' le' h

/-- Observable agreement abstracts the depth at which an outcome appears. -/
abbrev Agree (x y : Run R E X) : Prop :=
  ∀ s out, (∃ n, x s n = some out) ↔ (∃ n, y s n = some out)

/-- Every finite run has a sufficient budget, and every success at a finite
budget describes a run. -/
abbrev Sim (c : Comp R E X) (x : Run R E X) : Prop :=
  ∀ s out, Nonempty (c s out) ↔ ∃ n, x s n = some out

private abbrev graph (x : Run R E X) : Comp R E X :=
  fun s out => ULift.{max r err v} (PLift (∃ n, x s n = some out))

namespace Sim

private theorem self (x : Run R E X) : Sim (graph x) x :=
  fun _ _ => ⟨fun ⟨h⟩ => h.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

private theorem reflect {c d : Comp R E X} {x y : Run R E X} (hx : Sim c x) (hy : Sim d y)
    (h : Fuel.Agree x y) : Relational.Agree c d :=
  fun s o => (hx s o).trans ((h s o).trans (hy s o).symm)

private theorem sum {k : A → Comp R E X} {l : A → Run R E X}
    {f : B → Comp R E X} {g : B → Run R E X} (h : ∀ x, Sim (k x) (l x)) (i : ∀ y, Sim (f y) (g y)) :
    ∀ u, Sim (Sum.elim k f u) (Sum.elim l g u)
  | .inl a => h a
  | .inr b => i b

private theorem lift {x y : Run R E X} (h : Agree x y) : Relational.Agree (graph x) (graph y) :=
  reflect (self x) (self y) h

private theorem transfer {c d : Comp R E X} {x y : Run R E X} (hx : Sim c x) (hy : Sim d y)
    (h : Relational.Agree c d) : Agree x y :=
  fun s o => (hx s o).symm.trans ((h s o).trans (hy s o))

private theorem ret (x : X) : Sim (Relational.ret (R := R) (E := E) x) (Fuel.ret x) := by
  intro s out
  constructor
  · exact fun ⟨h⟩ => ⟨0, congrArg some h.down.down⟩
  · exact fun ⟨_, h⟩ => ⟨⟨⟨Option.some.inj h⟩⟩⟩

private theorem resume {k : X → Comp R E Y} {l : X → Run R E Y}
    (h : ∀ x, Sim (k x) (l x)) (w : Out R E X) (o : Out R E Y) :
    Nonempty (Relational.resume k w o) ↔ ∃ n, Fuel.resume l w n = some o := by
  cases w with
  | inl e =>
    constructor
    · exact fun ⟨h⟩ => ⟨0, congrArg some h.down.down⟩
    · exact fun ⟨_, h⟩ => ⟨⟨⟨Option.some.inj h⟩⟩⟩
  | inr v => exact h v.1 v.2 o

private theorem bind {c : Comp R E X} {u : Run R E X}
    {k : X → Comp R E Y} {l : X → Run R E Y} (hc : Sim c u) (h : ∀ x, Sim (k x) (l x)) :
    Sim (Relational.bind c k) (Fuel.bind u l) := by
  intro s out
  constructor
  · rintro ⟨w, hw, hr⟩
    obtain ⟨n, hn⟩ := (hc s w).mp ⟨hw⟩
    obtain ⟨j, hj⟩ := (resume h w out).mp ⟨hr⟩
    refine ⟨n + j, ?_⟩
    change (u s _).bind _ = _
    rw [u.stable (Nat.le_add_right n j) hn]
    exact resumeStable l w (Nat.le_add_left j n) hj
  · rintro ⟨n, hn⟩
    change (u s n).bind _ = _ at hn
    cases hw : u s n with
    | none => rw [hw] at hn; cases hn
    | some w =>
      rw [hw] at hn
      obtain ⟨cw⟩ := (hc s w).mpr ⟨n, hw⟩
      obtain ⟨kr⟩ := (resume h w out).mpr ⟨n, hn⟩
      exact ⟨⟨w, cw, kr⟩⟩

private theorem request {k : X → Comp R E Y} {l : X → Run R E Y}
    (h : ∀ x, Sim (k x) (l x)) (step : R → Out R E X) :
    Sim (fun s => Relational.resume k (step s)) (Fuel.request step l) :=
  fun s o => resume h (step s) o

private theorem complete {f : A → Comp R E (A ⊕ B)} {g : A → Run R E (A ⊕ B)}
    (h : ∀ a, Sim (f a) (g a)) {i o} (r : Loop (body f) i o) :
    ∃ n, iterate g i.1 i.2 n = some o := by
  induction r with
  | @exit i o p =>
    obtain ⟨n, hn⟩ := (h i.1 i.2 (pack (.inl o))).mp ⟨p⟩
    refine ⟨n + 1, ?_⟩
    rw [iterate, hn]
    cases o <;> rfl
  | @next i j o p _ ih =>
    obtain ⟨n, hn⟩ := (h i.1 i.2 (pack (.inr j))).mp ⟨p⟩
    obtain ⟨k, hk⟩ := ih
    refine ⟨n + k + 1, ?_⟩
    rw [iterate, (g i.1).stable (Nat.le_add_right n k) hn]
    exact (Fuel.iter g j.1).stable (Nat.le_add_left k n) hk

private theorem sound {f : A → Comp R E (A ⊕ B)} {g : A → Run R E (A ⊕ B)}
    (h : ∀ a, Sim (f a) (g a)) {a s o n} (ok : iterate g a s n = some o) :
    Nonempty (Loop (body f) (a, s) o) := by
  induction n generalizing a s with
  | zero => cases ok
  | succ n ih =>
    rw [iterate] at ok
    cases hw : g a s n with
    | none => rw [hw] at ok; cases ok
    | some w =>
      rw [hw] at ok
      obtain ⟨p⟩ := (h a s w).mpr ⟨n, hw⟩
      cases w with
      | inl _ =>
        cases Option.some.inj ok
        exact ⟨.exit p⟩
      | inr v =>
        cases v with
        | mk u t =>
          cases u with
          | inr b =>
            cases Option.some.inj ok
            exact ⟨.exit p⟩
          | inl a' =>
            obtain ⟨r⟩ := ih (a := a') (s := t) ok
            exact ⟨.next (a' := (a', t)) p r⟩

private theorem iter {f : A → Comp R E (A ⊕ B)} {g : A → Run R E (A ⊕ B)}
    (h : ∀ a, Sim (f a) (g a)) (a : A) :
    Sim (Relational.iter f a) (Fuel.iter g a) :=
  fun _ _ => ⟨fun ⟨r⟩ => complete h r, fun ⟨_, ok⟩ => sound h ok⟩

end Sim
end Fuel

variable {L : Sig.{s,p,e}} {V : L.Base → Type v}

/-- Run one response path on a deterministic machine. Exhausting the loop
budget produces `none`. A stop remains visible as `some (.inl e)`. -/
@[reducible] def ElgotModel.fuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V) :
    ElgotModel L where
  ValBase := V
  pureOp := ops
  Comp := Fuel.Run R E
  ret := Fuel.ret
  bind := Fuel.bind
  effOp := fun {_ B _} op a k => Fuel.request (X := Val V B) (fun s => m (⟨op, a⟩, s)) k
  iter := Fuel.iter

open Fuel

/-- The relational model supplies laws for *all* stable fuel computations,
including those unrelated to a particular sequent term. -/
def LawfulElgotModel.fuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V) :
    LawfulElgotModel L where
  toElgotModel := ElgotModel.fuel m ops
  Rel := Fuel.Agree
  refl _ _ _ := Iff.rfl
  symm h s o := (h s o).symm
  trans h i s o := (h s o).trans (i s o)
  bindCongr := by
    intro X Y x y f g hx hf
    exact Sim.transfer
      (Sim.bind (Sim.self x) (fun z => Sim.self (f z)))
      (Sim.bind (Sim.self y) (fun z => Sim.self (g z)))
      (Relational.bindCongr (Sim.lift hx) (fun z => Sim.lift (hf z)))
  retBind x k := Sim.transfer
    (Sim.bind (Sim.ret x) (fun z => Sim.self (k z))) (Sim.self (k x)) (Relational.retBind _ _)
  bindRet x := Sim.transfer (Sim.bind (Sim.self x) Sim.ret) (Sim.self x) (Relational.bindRet _)
  bindAssoc x f g := Sim.transfer
    (Sim.bind (Sim.bind (Sim.self x) (fun z => Sim.self (f z))) (fun z => Sim.self (g z)))
    (Sim.bind (Sim.self x) (fun z => Sim.bind (Sim.self (f z)) (fun y => Sim.self (g y))))
    (Relational.bindAssoc _ _ _)
  effOpCongr := by
    intro A B X op a k l h s o
    change (∃ n, Fuel.resume k (m (⟨op, a⟩, s)) n = some o) ↔
      (∃ n, Fuel.resume l (m (⟨op, a⟩, s)) n = some o)
    cases m (⟨op, a⟩, s) with
    | inl _ => exact Iff.rfl
    | inr w => exact h w.1 w.2 o
  effOpBind := by
    intro A B X Y op a k f s o
    change (∃ n, (Fuel.resume k (m (⟨op, a⟩, s)) n).bind (fun w => Fuel.resume f w n) = some o) ↔
      (∃ n, Fuel.resume (fun b => Fuel.bind (k b) f) (m (⟨op, a⟩, s)) n = some o)
    cases m (⟨op, a⟩, s) <;> exact Iff.rfl
  iterCongr := by
    intro X Y f g h a
    exact Sim.transfer (Sim.iter (fun z => Sim.self (f z)) a)
      (Sim.iter (fun z => Sim.self (g z)) a) (Relational.iterCongr (fun z => Sim.lift (h z)) a)
  iterFix f a := Sim.transfer
    (Sim.iter (fun z => Sim.self (f z)) a)
    (Sim.bind (Sim.self (f a)) (Sim.sum (Sim.iter (fun z => Sim.self (f z))) Sim.ret))
    (Relational.iterFix _ _)
  iterNatural f k a := Sim.transfer
    (Sim.bind (Sim.iter (fun z => Sim.self (f z)) a) (fun z => Sim.self (k z)))
    (Sim.iter (fun z => Sim.bind (Sim.self (f z)) (Sim.sum (fun x => Sim.ret (.inl x))
        (fun y => Sim.bind (Sim.self (k y)) (fun u => Sim.ret (.inr u))))) a)
    (Relational.iterNatural _ _ _)
  iterCodiag f a := Sim.transfer
    (Sim.iter (Sim.iter (fun z => Sim.self (f z))) a)
    (Sim.iter (fun z => Sim.bind (Sim.self (f z)) (fun u => Sim.ret (Sum.elim Sum.inl id u))) a)
    (Relational.iterCodiag _ _)
  iterUniform f g h e a := Sim.transfer
    (Sim.iter (fun z => Sim.self (f z)) (h a))
    (Sim.iter (fun z => Sim.self (g z)) a)
    (Relational.iterUniform _ _ h (fun z => Sim.reflect (Sim.self (f (h z)))
      (Sim.bind (Sim.self (g z)) (fun t => Sim.ret (Sum.map h id t))) (e z)) a)

mutual
  private theorem Consumer.simFuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) → (ρ : Env V Γ) →
      (x : Val V A) → Sim (k.eval (ElgotModel.rel m ops) ρ x) (k.eval (ElgotModel.fuel m ops) ρ x)
    | _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, .covar i, _, x => Sim.ret (ExitVal.inject i x)
    | _, _, _, .muTilde d, ρ, x => d.simFuel m ops ⟨x, ρ⟩
    | _, _, _, .drop d, ρ, _ => d.simFuel m ops ρ
    | _, _, _, .split mask d, ρ, x => d.simFuel m ops (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ)
    | _, _, _, .caseSum l w r, ρ, x =>
      Sim.sum (l.simFuel m ops (w.split ρ).1) (r.simFuel m ops (w.split ρ).2) x

  private theorem Command.simFuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (ρ : Env V Γ) →
      Sim (d.eval (ElgotModel.rel m ops) ρ) (d.eval (ElgotModel.fuel m ops) ρ)
    | _, _, .cut p w k, ρ => k.simFuel m ops (w.split ρ).2 (p.evalVal V ops (w.split ρ).1)
    | _, _, .join d w k, ρ => Sim.bind (d.simFuel m ops (w.split ρ).1)
        (Sim.sum (k.simFuel m ops (w.split ρ).2) Sim.ret)
    | _, _, .perform op p w k, ρ => Sim.request (k.simFuel m ops (w.split ρ).2)
        (fun s => m (⟨op, p.evalVal V ops (w.split ρ).1⟩, s))
    | _, _, .loop p w k, ρ => Sim.iter (k.simFuel m ops (w.split ρ).2) (p.evalVal V ops (w.split ρ).1)
end

/-- The finite-run relation is adequate at every outcome, including stops. -/
theorem Command.relIffFuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V)
    {D Γ : Ctx L.Base} (d : Command L D Γ) (ρ : Env V Γ) (s : R) (out : Out R E (ExitVal V D)) :
    Nonempty (d.eval (ElgotModel.rel m ops) ρ s out) ↔
      ∃ n, d.eval (ElgotModel.fuel m ops) ρ s n = some out :=
  d.simFuel m ops ρ s out

private theorem Fuel.evalResume (m : Container.Machine (Eff L V) R E) (n : Nat)
    {f : X → Run R E Y} {k : X → Container.Free (Eff L V) Y}
    (h : ∀ x s, f x s n = some (m.run (k x) s)) (w : Out R E X) :
    Fuel.resume f w n = some (m.resume k w) := by
  cases w with
  | inl _ => rfl
  | inr z => exact h z.1 z.2

mutual
  theorem Consumer.evalFree_fuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) → (h : k.isAcyclic) →
      (ρ : Env V Γ) → (x : Val V A) → (s : R) → (n : Nat) →
      k.eval (ElgotModel.fuel m ops) ρ x s n = some (m.run (k.evalFree V ops h ρ x) s)
    | _, _, _, .absurd, _, _, x, _, _ => PEmpty.elim x
    | _, _, _, .covar _, _, _, _, _, _ => rfl
    | _, _, _, .muTilde d, h, ρ, x, s, n => d.evalFree_fuel m ops h ⟨x, ρ⟩ s n
    | _, _, _, .drop d, h, ρ, _, s, n => d.evalFree_fuel m ops h ρ s n
    | _, _, _, .split mask d, h, ρ, x, s, n => d.evalFree_fuel m ops h (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ) s n
    | _, _, _, .caseSum l w r, h, ρ, x, s, n => by
      cases x with
      | inl a => exact l.evalFree_fuel m ops h.1 (w.split ρ).1 a s n
      | inr b => exact r.evalFree_fuel m ops h.2 (w.split ρ).2 b s n

  /-- An acyclic term needs no loop budget. It agrees with the free request
  interpreter at every depth, including zero. -/
  theorem Command.evalFree_fuel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (h : d.isAcyclic) → (ρ : Env V Γ) →
      (s : R) → (n : Nat) →
      d.eval (ElgotModel.fuel m ops) ρ s n = some (m.run (d.evalFree V ops h ρ) s)
    | _, _, .cut p w k, h, ρ, s, n =>
      k.evalFree_fuel m ops h (w.split ρ).2 (p.evalVal V ops (w.split ρ).1) s n
    | _, _, .join d w k, h, ρ, s, n => by
      let r := w.split ρ
      let f := Sum.elim (k.eval (ElgotModel.fuel m ops) r.2) (Fuel.ret (R := R) (E := E))
      let g := Sum.elim (k.evalFree V ops h.2 r.2) Container.Free.pure
      change (d.eval (ElgotModel.fuel m ops) r.1 s n).bind (fun w => Fuel.resume f w n) =
        some (m.run ((d.evalFree V ops h.1 r.1).bind g) s)
      rw [d.evalFree_fuel, m.runBind]
      refine Fuel.evalResume m n (f := f) (k := g) ?_ _
      intro z t
      cases z with
      | inl a => exact k.evalFree_fuel m ops h.2 r.2 a t n
      | inr _ => rfl
    | _, _, .perform op p w k, h, ρ, s, n => by
      let r := w.split ρ
      let q : Request L V := ⟨op, p.evalVal V ops r.1⟩
      let f := k.eval (ElgotModel.fuel m ops) r.2
      let g := k.evalFree V ops h r.2
      change Fuel.resume f (m (q, s)) n = some (m.run (.request q g) s)
      unfold Container.Machine.run Container.Free.thread Container.Free.run
      cases m (q, s) with
      | inl _ => rfl
      | inr t => exact k.evalFree_fuel m ops h r.2 t.1 t.2 n
    | _, _, .loop _ _ _, h, _, _, _ => False.elim h
end

/-- For acyclic commands, the relational outcomes are exactly those of the
free interpretation run on the same machine. -/
theorem Command.evalFree_rel (m : Container.Machine (Eff L V) R E) (ops : PureOp L V)
    {D Γ : Ctx L.Base} (d : Command L D Γ) (ha : d.isAcyclic) (ρ : Env V Γ)
    (s : R) (out : Out R E (ExitVal V D)) :
    Nonempty (d.eval (ElgotModel.rel m ops) ρ s out) ↔ m.run (d.evalFree V ops ha ρ) s = out :=
  (d.relIffFuel m ops ρ s out).trans
    ⟨fun ⟨n, h⟩ => Option.some.inj ((d.evalFree_fuel m ops ha ρ s n).symm.trans h),
     fun h => ⟨0, (d.evalFree_fuel m ops ha ρ s 0).trans (congrArg some h)⟩⟩

/-- Specialize an Elgot law to the script interpreter. At acyclic endpoints
this determines the exact tree of requests, including all possible replies. -/
theorem Command.evalFree_agreement [DecidableEq (Request L V)] (ops : PureOp L V)
    {D Γ Δ : Ctx L.Base} (d : Command L D Γ) (e : Command L D Δ)
    (ha : d.isAcyclic) (hb : e.isAcyclic) (ρ : Env V Γ) (τ : Env V Δ)
    (same : Relational.Agree (d.eval (ElgotModel.rel Container.Script.machine ops) ρ)
      (e.eval (ElgotModel.rel Container.Script.machine ops) τ)) :
    Container.Free.Agreement (d.evalFree V ops ha ρ) (e.evalFree V ops hb τ) := by
  refine @Container.Script.agreement (Eff L V) _ ‹DecidableEq (Request L V)› _ _ fun s => ?_
  have run := (d.evalFree_rel Container.Script.machine ops ha ρ s _).mpr rfl
  exact ((e.evalFree_rel Container.Script.machine ops hb τ s _).mp ((same s _).mp run)).symm

end Sonatina.Sequent
