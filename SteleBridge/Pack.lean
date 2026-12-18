import SteleBridge.Elab

/-! # Scalar local frames

Only written locals travel through a join or loop. The packed payload
supplies the updated bindings. All other values are read from the original
environment, weakened past the slots introduced when unpacking.
-/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {Γ Δ Γ₁ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {l l' : Data}

def Field (p : Param) (l : Data) (v : Nat) : Prop :=
  ∃ x, l.get? p.name = some x ∧ Represents p.ty v x

def Packed : (vs : List Param) → Data → Val V (frame vs) → Prop
  | [] => fun _ _ => True
  | [p] => fun l x => Field p l x
  | p :: b :: vs => fun l x => Field p l x.1 ∧ Packed (b :: vs) l x.2

private theorem field_ok {p a} (sync : Sync s ρ l) (ok : field p s = .ok a) :
    Field p l (prod a ρ) := by
  unfold field at ok
  cases eq : findVar s p.name <;> rw [eq] at ok
  · cases ok
  next r =>
    have found := sync.find eq
    change (check p.ty r.1.ty >>= fun _ => pure (var (L := L) r.2)) = Except.ok a at ok
    unfold check at ok
    by_cases ty : p.ty = r.1.ty
    · rw [if_pos ty] at ok
      cases ok
      unfold Field
      rw [prod_var, ty]
      exact found
    · rw [if_neg ty] at ok; cases ok

theorem pack_ok {vs : List Param} {a : TProd L (frame vs) Γ}
    (sync : Sync s ρ l) (ok : pack s vs = .ok a) : Packed vs l (prod a ρ) := by
  induction vs with
  | nil => trivial
  | cons p vs ih =>
    cases vs with
    | nil => exact field_ok sync ok
    | cons b vs =>
      rw [pack] at ok
      cases hp : field p s <;> rw [hp] at ok
      · cases ok
      cases hb : pack s (b :: vs) <;> rw [hb] at ok <;> cases ok
      rename_i x y
      apply (congrArg (Packed (p :: b :: vs) l) (prod_pair x y ρ)).mpr
      exact ⟨field_ok sync hp,ih hb⟩

private def Pending (s : Locals Γ) (ρ : Env V Γ) (l : Data) (vs : List Param) : Prop :=
  ∀ a ∈ s, a.1.name ∉ vs.map Param.name → Field a.1 l (All.lookup ρ a.2)

private theorem Pending.push {p vs n} (h : Pending s ρ l (p :: vs)) (hx : Field p l n) :
    Pending (pushVar p s) (n,ρ) l vs := by
  intro a ha skip
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hx
  obtain ⟨⟨q,j⟩,mem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨mem,neq⟩ := List.mem_filter.mp mem
  have ne : q.name ≠ p.name := by simpa using neq
  have val := h _ mem (by simpa using And.intro ne skip)
  rw [lookup_embed]
  change Field q l (All.lookup ((Thin.id Γ).select ρ) j)
  rw [Thin.selectId]
  exact val

private theorem Pending.shift {A vs} (h : Pending s ρ l vs) (x : Val V A) :
    Pending (Internal.shift (.skip (x := A) (Thin.id _)) s) (x,ρ) l vs := by
  intro a ha skip
  obtain ⟨⟨q,j⟩,mem,rfl⟩ := List.mem_map.mp ha
  rw [lookup_embed]
  change Field q l (All.lookup ((Thin.id Γ).select ρ) j)
  rw [Thin.selectId]
  exact h _ mem skip

private theorem Pending.swap {p q vs} (h : Pending s ρ l (p :: q :: vs)) :
    Pending s ρ l (q :: p :: vs) := by
  intro a ha skip
  apply h _ ha
  simp only [List.map_cons, List.mem_cons] at skip ⊢
  exact fun bad => skip (or_left_comm.mp bad)

private theorem Pending.done (h : Pending s ρ l []) : Sync s ρ l :=
  fun a ha => h a ha (by simp)

theorem Sync.retainScalars (h : Sync s ρ l) (hidden) :
    Sync (Internal.retainScalars hidden s) ρ l :=
  fun a ha => h a (List.mem_filter.mp ha).1

private theorem tail_ok {E : Type} {T : Sequent.Ty L.Base}
    (m : Container.Machine (Eff L.Base L.Eff V) State E)
    (c : TCons L T (W :: T :: Γ) Δ) (ρ : Env V Γ) (x : Val V W) (y : Val V T) :
    cons m (unpackTail c) ρ (x,y) = cons m c (x,y,ρ) y := by
  rcases c with ⟨_,j,_,i,k⟩
  cases k <;> unfold unpackTail <;> rw [cons_splitPair]
  case drop => rfl
  all_goals rw [cmd_cut, prod_var]; rfl

private theorem unpack_general {E : Type}
    (m : Container.Machine (Eff L.Base L.Eff V) State E) (k : Tail Δ) :
    ∀ (vs : List Param) {Γ : Internal.Ctx} (s : Locals Γ) (ρ : Env V Γ)
    (v : Val V (frame vs)) (c : TCons L (frame vs) Γ Δ),
    Pending s ρ l vs → unpack k vs s = .ok c → Packed vs l v →
    ∃ (Γ₁ : Internal.Ctx) (s' : Locals Γ₁) (ρ' : Env V Γ₁) (d : C Γ₁ Δ), k s' = .ok d ∧
      Sync s' ρ' l ∧ cons m c ρ v = cmd m d ρ'
  | [], _, s, ρ, v, c, h, ok, _ => by
    rw [unpack] at ok
    cases eq : k s <;> rw [eq] at ok <;> cases ok
    exact ⟨_,s,ρ,_,eq,h.done,cons_drop ..⟩
  | [p], Γ, s, ρ, v, c, h, ok, packed => by
    rw [unpack] at ok
    cases eq : k (pushVar p s) <;> rw [eq] at ok <;> cases ok
    exact ⟨W :: Γ,_,(v,ρ),_,eq,(h.push packed).done,cons_bind ..⟩
  | [p,q], Γ, s, ρ, v, c, h, ok, packed => by
    rw [unpack] at ok
    cases eq : k (pushVar p (pushVar q s)) <;> rw [eq] at ok <;> cases ok
    exact ⟨W :: W :: Γ,_,(v.1,v.2,ρ),_,eq,((h.swap.push packed.2).push packed.1).done,
      cons_splitPair ..⟩
  | p :: q :: b :: vs, Γ, s, ρ, v, c, h, ok, packed => by
    let t := frame (q :: b :: vs)
    let scope := pushVar p (shift (.skip (x := t) (Thin.id Γ)) s)
    rw [unpack] at ok
    cases eq : unpack k (q :: b :: vs) scope <;> rw [eq] at ok <;> cases ok
    obtain ⟨Γ₁,s',ρ',d,eq',sync,run⟩ := unpack_general m k (q :: b :: vs)
      scope (v.1,v.2,ρ) v.2 _ ((h.shift v.2).push packed.1)
      eq packed.2
    refine ⟨Γ₁,s',ρ',d,eq',sync,?_⟩
    rename_i c
    exact (tail_ok m c ρ v.1 v.2).trans run

/-- Only names in the write set may change. The frame supplies exactly
their updated values to the enclosing continuation. -/
def FrameUpdate (s : Locals Γ) (writes : List String) (l l' : Data)
    (v : Val V (frame (locals writes s))) : Prop :=
  Rest writes l l' ∧ Packed (locals writes s) l' v

theorem unpack_ok {E : Type} {writes : List String} {k : Tail Δ}
    {c : TCons L (frame (locals writes s)) Γ Δ} {v : Val V (frame (locals writes s))}
    (localsOk : Sync s ρ l)
    (ok : unpack k (locals writes s) s = .ok c)
    (update : FrameUpdate s writes l l' v)
    (m : Container.Machine (Eff L.Base L.Eff V) State E) :
    ∃ (Γ₁ : Internal.Ctx) (s' : Locals Γ₁) (ρ' : Env V Γ₁) (d : C Γ₁ Δ), k s' = .ok d ∧
      Sync s' ρ' l' ∧ cons m c ρ v = cmd m d ρ' := by
  have sync := localsOk
  obtain ⟨rest,packed⟩ := update
  refine unpack_general m k _ _ _ _ _ ?_ ok packed
  intro a ha clean
  have unchanged : a.1.name ∉ writes := by
    intro mem
    exact clean (List.mem_map.mpr ⟨a.1,List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨ha,by simpa using mem⟩,rfl⟩,rfl⟩)
  obtain ⟨x,eq,rep⟩ := sync a ha
  exact ⟨x,(rest _ unchanged).trans eq,rep⟩

end SteleBridge.Elab
