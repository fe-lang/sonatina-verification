import Frontend.Stele.Dialect
import Sonatina.Sequent.Fuel

/-! The permission monitor traps exactly at a forbidden state change. -/
set_option autoImplicit false
namespace SteleBridge.Static
open Prelude Sonatina Sonatina.Sequent Sonatina.Binding Frontend.Stele

/-- False denotes a clean revert. True is a forbidden static write. -/
def step {A B : Sequent.Ty Unit} (write : Bool) (s : State) :
    L.Eff A B → Val V A → Relational.Out State Bool (Val V B)
  | .inl op, x => .inr (CallEnv.read (V := V) s.fields op x,s)
  | .inr (.inl .load), k => .inr (wrap256 (s.store (wrap256 k)),s)
  | .inr (.inl .store), x => if write then .inr (⟨⟩,s.put x.1 x.2) else .inl true
  | .inr (.inr .revert), _ => .inl false
  | .inr (.inr .hash), x => .inr (s.hash x.1 x.2,s)
  | .inr (.inr .log), _ => if write then .inr (⟨⟩,s) else .inl true
  | .inr (.inr (.extra (.env f))), _ => .inr (wrap256 (s.aux.read f),s)
  | .inr (.inr (.extra .bitNot)), x => .inr ((Scalar.lnot (Scalar.ofNat x)).val,s)
  | .inr (.inr (.extra (.binary op))), x =>
      .inr ((op.apply (Scalar.ofNat x.1) (Scalar.ofNat x.2)).val,s)
  | .inr (.inr (.extra (.immutable name))), _ => .inr (wrap256 (s.aux.imm name),s)
  | .inr (.inr (.extra .gas)), _ => .inr s.gas
  | .inr (.inr (.extra (.query q))), a => .inr (s.query q a,s)
  | .inr (.inr (.extra (.message c))), x =>
    if write || c.kind != .call || wrap256 x.1.2 == 0 then .inr (s.message c x) else .inl true
  | .inr (.inr (.extra (.call (.call i)))), x => Table.respond s.aux.procedures i x false s
  | .inr (.inr (.extra .tload)), k => .inr (wrap256 (s.aux.transient (wrap256 k)),s)
  | .inr (.inr (.extra .tstore)), x =>
    if write then .inr (⟨⟩,s.putTransient x.1 x.2) else .inl true

def machine : Container.Machine (Eff L.Base L.Eff V) State Bool :=
  fun q => step false q.2 q.1.op q.1.arg

/-- The frame permission is fixed on entry and stays with the provider state.
The instruction stream is independent of the permission bit. -/
abbrev Frame := Bool × State

def tag {E X : Type} (write : Bool) (stop : E → Bool) :
    Relational.Out State E X → Relational.Out Frame Bool X
  | .inl e => .inl (stop e)
  | .inr (x,t) => .inr (x,write,t)

def monitor : Container.Machine (Eff L.Base L.Eff V) Frame Bool :=
  fun q => tag q.2.1 id (step q.2.1 q.2.2 q.1.op q.1.arg)

/-- A specialization of the shared monitor, including its stop encoding. -/
structure Mode (E : Type) where
  writable : Bool
  provider : Container.Machine (Eff L.Base L.Eff V) State E
  stop : E → Bool
  agrees : ∀ q s, monitor (q,writable,s) = tag writable stop (provider (q,s))

def watching : Mode Bool := ⟨false,machine,id,fun _ _ => rfl⟩

def mutable : Mode Unit where
  writable := true
  provider := Frontend.Stele.machine
  stop _ := false
  agrees := by
    rintro ⟨op,x⟩ s
    cases op with
    | inl => rfl
    | inr op => cases op with
      | inl op => cases op <;> rfl
      | inr op => cases op with
        | extra op =>
          cases op <;> try rfl
          case call op =>
            cases op with
            | call i =>
              change tag true id (Table.respond s.aux.procedures i x false s) =
                tag true _ (Table.respond s.aux.procedures i x () s)
              unfold Table.respond
              split
              · rename_i h
                unfold Procedure.respond
                cases (s.aux.procedures.get ⟨i.val,h⟩).code.result x <;> rfl
              · rfl
        | _ => rfl

namespace Mode
open Fuel
variable {E X Y : Type} (m : Mode E)

/-- The projection is exact at every fuel, so it preserves timeouts too. -/
def Projects (x : Run State E X) (y : Run Frame Bool X) : Prop :=
  ∀ s k, y (m.writable,s) k = (x s k).map (tag m.writable m.stop)

variable {m} {f : X → Run State E Y} {g : X → Run Frame Bool Y}

private theorem resume (h : ∀ a, m.Projects (f a) (g a)) (out : Relational.Out State E X) (k : Nat) :
    Fuel.resume g (tag m.writable m.stop out) k =
      (Fuel.resume f out k).map (tag m.writable m.stop) := by
  rcases out with _ | ⟨a,t⟩
  · rfl
  · exact h a t k

private theorem bind {x : Run State E X} {y : Run Frame Bool X}
    (u : m.Projects x y) (h : ∀ a, m.Projects (f a) (g a)) :
    m.Projects (Fuel.bind x f) (Fuel.bind y g) := by
  intro s k
  change (y _ k).bind _ = ((x s k).bind _).map _
  rw [u]
  cases x s k with
  | none => rfl
  | some w => exact resume h w k

private theorem iter {p : X → Run State E (X ⊕ Y)} {q : X → Run Frame Bool (X ⊕ Y)}
    (h : ∀ a, m.Projects (p a) (q a)) (x : X) :
    m.Projects (Fuel.iter p x) (Fuel.iter q x) := by
  intro s k
  change iterate q x _ k = (iterate p x s k).map _
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    rw [iterate,iterate,h]
    rcases p x s k with _ | (_ | ⟨(a | b),t⟩)
    · rfl
    · rfl
    · exact ih a t
    · rfl

mutual
  private theorem consumer (m : Mode E) :
      {A : Sequent.Ty Unit} → {Δ Γ Ω : Ctx Unit} → (j : Thin Δ Ω) → (c : Consumer L A Γ Δ) → (ρ : Env V Γ) →
      (x : Val V A) → m.Projects (c.evalIn (ElgotModel.fuel m.provider ops) j ρ x)
        (c.evalIn (ElgotModel.fuel monitor ops) j ρ x)
    | _, _, _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _ => fun _ _ => rfl
    | _, _, _, _, j, .muTilde d, ρ, x => m.command j d ⟨x,ρ⟩
    | _, _, _, _, j, .drop d, ρ, _ => m.command j d ρ
    | _, _, _, _, j, .splitBoth d, ρ, x => m.command j d (x.1,x.2,ρ)
    | _, _, _, _, j, .splitFst d, ρ, x => m.command j d (x.1,ρ)
    | _, _, _, _, j, .splitSnd d, ρ, x => m.command j d (x.2,ρ)
    | _, _, _, _, j, .loop k, ρ, x => iter (m.consumer (.keep j) k ρ) x
    | _, _, _, _, j, .caseSum l w u r, ρ, x => by
      cases x with
      | inl a => exact m.consumer (u.thinLeft.comp j) l (w.split ρ).1 a
      | inr b => exact m.consumer (u.thinRight.comp j) r (w.split ρ).2 b

  theorem command (m : Mode E) :
      {Δ Γ Ω : Ctx Unit} → (j : Thin Δ Ω) → (d : Command L Γ Δ) → (ρ : Env V Γ) →
      m.Projects (d.evalIn (ElgotModel.fuel m.provider ops) j ρ)
        (d.evalIn (ElgotModel.fuel monitor ops) j ρ)
    | _, _, _, j, .cut p w k, ρ => by exact m.consumer j k (w.split ρ).2 (p.evalVal V ops (w.split ρ).1)
    | _, _, _, j, .join d w u k, ρ => by
      refine bind (m.command (.keep (u.thinLeft.comp j)) d (w.split ρ).1) ?_
      rintro (a|b)
      · exact m.consumer (u.thinRight.comp j) k (w.split ρ).2 a
      · exact fun _ _ => rfl
    | _, _, _, j, .perform op p w k, ρ => by
      intro s n
      let q : Request L.Base L.Eff V := ⟨op,p.evalVal V ops (w.split ρ).1⟩
      change Fuel.resume _ (monitor (q,m.writable,s)) n =
        (Fuel.resume _ (m.provider (q,s)) n).map _
      rw [m.agrees]
      exact resume (m.consumer j k (w.split ρ).2) _ n
end
end Mode
end SteleBridge.Static
