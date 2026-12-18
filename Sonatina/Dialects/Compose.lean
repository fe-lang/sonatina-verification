import Sonatina.Sequent
import Prelude.Container.Frame

/-!
# Combining operations over a shared set of sorts

An injection changes only the operation symbols. The types, occurrence
witnesses, environments, and return interfaces are shared definitionally.
-/

set_option autoImplicit false
namespace Sonatina.Sequent
open Prelude Sonatina.Binding

universe s p₁ p₂ e₁ e₂ v c e r err w z b

variable {B : Type s}
  {P₁ : Ty B → Ty B → Type p₁} {P₂ : Ty B → Ty B → Type p₂}
  {E₁ : Ty B → Ty B → Type e₁} {E₂ : Ty B → Ty B → Type e₂}
  {V : B → Type v}

/-- Each operation retains its argument and return types and a tag
identifying its defining slice. -/
abbrev Sig.sum (P₁ : Ty B → Ty B → Type p₁) (E₁ : Ty B → Ty B → Type e₁)
    (P₂ : Ty B → Ty B → Type p₂) (E₂ : Ty B → Ty B → Type e₂) : Sig :=
  ⟨B, fun A C => P₁ A C ⊕ P₂ A C, fun A C => E₁ A C ⊕ E₂ A C⟩

/-- Combining pure interpretations does not depend on either effect alphabet. -/
def PureOp.sum (f : {A C : Ty B} → P₁ A C → Val V A → Val V C)
    (g : {A C : Ty B} → P₂ A C → Val V A → Val V C) :
    {A C : Ty B} → (P₁ A C ⊕ P₂ A C) → Val V A → Val V C
  | _, _, .inl op => f op
  | _, _, .inr op => g op

/-- Sort-preserving interpretation of the operation symbols. -/
structure SigHom (P₁ : Ty B → Ty B → Type p₁) (E₁ : Ty B → Ty B → Type e₁)
    (P₂ : Ty B → Ty B → Type p₂) (E₂ : Ty B → Ty B → Type e₂) where
  pure : {A C : Ty B} → P₁ A C → P₂ A C
  eff  : {A C : Ty B} → E₁ A C → E₂ A C

def SigHom.inl : SigHom P₁ E₁ (Sig.sum P₁ E₁ P₂ E₂).Pure (Sig.sum P₁ E₁ P₂ E₂).Eff :=
  ⟨Sum.inl, Sum.inl⟩

def SigHom.inr : SigHom P₂ E₂ (Sig.sum P₁ E₁ P₂ E₂).Pure (Sig.sum P₁ E₁ P₂ E₂).Eff :=
  ⟨Sum.inr, Sum.inr⟩

section Mapping

variable (h : SigHom P₁ E₁ P₂ E₂)

def Producer.mapSig : {A : Ty B} → {Γ : Ctx B} → Producer ⟨B,P₁,E₁⟩ A Γ →
    Producer ⟨B,P₂,E₂⟩ A Γ
  | _, _, .var => .var
  | _, _, .unit => .unit
  | _, _, .inl p => .inl (p.mapSig)
  | _, _, .inr p => .inr (p.mapSig)
  | _, _, .pair p w q => .pair (p.mapSig) w (q.mapSig)
  | _, _, .prim op p => .prim (h.pure op) (p.mapSig)

mutual
  def Consumer.mapSig : {A : Ty B} → {D Γ : Ctx B} → Consumer ⟨B,P₁,E₁⟩ A D Γ →
      Consumer ⟨B,P₂,E₂⟩ A D Γ
    | _, _, _, .absurd => .absurd
    | _, _, _, .covar => .covar
    | _, _, _, .muTilde d => .muTilde (d.mapSig)
    | _, _, _, .drop d => .drop (d.mapSig)
    | _, _, _, .split m d => .split m (d.mapSig)
    | _, _, _, .caseSum l u w r => .caseSum (l.mapSig) u w (r.mapSig)

  def Command.mapSig : {D Γ : Ctx B} → Command ⟨B,P₁,E₁⟩ D Γ → Command ⟨B,P₂,E₂⟩ D Γ
    | _, _, .loop p w k => .loop (p.mapSig h) w (k.mapSig)
    | _, _, .cut p w k => .cut (p.mapSig h) w (k.mapSig)
    | _, _, .perform op p w k => .perform (h.eff op) (p.mapSig h) w (k.mapSig)
    | _, _, .join d u w k => .join (d.mapSig) u w (k.mapSig)
end

/-- Interpret the smaller language by forwarding symbols to the larger one. -/
@[reducible] def SigHom.pull (M : ElgotModel.{s,p₂,e₂,v,c} ⟨B,P₂,E₂⟩) :
    ElgotModel.{s,p₁,e₁,v,c} ⟨B,P₁,E₁⟩ where
  ValBase := M.ValBase
  pureOp op := M.pureOp (h.pure op)
  Comp := M.Comp
  ret := M.ret
  bind := M.bind
  effOp op := M.effOp (h.eff op)
  iter := M.iter

theorem Producer.eval_mapSig (M : ElgotModel ⟨B,P₂,E₂⟩) :
    {A : Ty B} → {Γ : Ctx B} → (p : Producer ⟨B,P₁,E₁⟩ A Γ) → (ρ : Env M.ValBase Γ) →
    (p.mapSig h).eval M.toModel ρ = p.eval (h.pull M).toModel ρ
  | _, _, .unit, _ | _, _, .var, _ => rfl
  | _, _, .inl p, ρ => congrArg Sum.inl (p.eval_mapSig M ρ)
  | _, _, .inr p, ρ => congrArg Sum.inr (p.eval_mapSig M ρ)
  | _, _, .prim op p, ρ => congrArg (M.pureOp (h.pure op)) (p.eval_mapSig M ρ)
  | _, _, .pair p w q, ρ => Prod.ext
      (p.eval_mapSig M (w.split ρ).1) (q.eval_mapSig M (w.split ρ).2)

/-- A raw model supplies operations but no observation relation. Only
reflexivity and the three continuation congruences are needed here. -/
structure ElgotModel.Congruent (M : ElgotModel.{s,p₂,e₂,v,c} ⟨B,P₂,E₂⟩)
  (rel : {X : Type v} → M.Comp X → M.Comp X → Prop) : Prop where
  same : ∀ {X} (x : M.Comp X), rel x x
  joinStep : ∀ {A : Ty B} {D : Ctx B} {x y : M.Comp (ExitVal M.ValBase (A :: D))}
    {k l : Val M.ValBase A → M.Comp (ExitVal M.ValBase D)}, rel x y →
    (∀ a, rel (k a) (l a)) → rel (resume M.toModel x k) (resume M.toModel y l)
  request : ∀ {A C X} (op : E₂ A C) (a : Val M.ValBase A)
    {k l : Val M.ValBase C → M.Comp X}, (∀ b, rel (k b) (l b)) →
    rel (M.effOp op a k) (M.effOp op a l)
  iteration : ∀ {X Y} {f g : X → M.Comp (X ⊕ Y)}, (∀ a, rel (f a) (g a)) →
    ∀ a, rel (M.iter f a) (M.iter g a)

section
variable (M : ElgotModel.{s,p₂,e₂,v,c} ⟨B,P₂,E₂⟩)
  (rel : {X : Type v} → M.Comp X → M.Comp X → Prop)
  (ok : M.Congruent rel)
include ok in
mutual
  theorem Consumer.eval_mapSig_of_congr :
      {A : Ty B} → {D Γ Z : Ctx B} → (t : Thin D Z) → (k : Consumer ⟨B,P₁,E₁⟩ A D Γ) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      rel ((k.mapSig h).evalIn M t ρ x) (k.evalIn (h.pull M) t ρ x)
    | _, _, _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _ => ok.same _
    | _, _, _, _, t, .muTilde d, ρ, x => d.eval_mapSig_of_congr t (x,ρ)
    | _, _, _, _, t, .drop d, ρ, _ => d.eval_mapSig_of_congr t ρ
    | _, _, _, _, t, .split m d, ρ, x =>
      d.eval_mapSig_of_congr t (All.append (m.select (x.1,x.2,⟨⟩)) ρ)
    | _, _, _, _, t, .caseSum l u w r, ρ, x => by
      cases x with
      | inl a => exact l.eval_mapSig_of_congr (u.thinLeft.comp t) (w.split ρ).1 a
      | inr b => exact r.eval_mapSig_of_congr (u.thinRight.comp t) (w.split ρ).2 b

  theorem Command.eval_mapSig_of_congr :
      {D Γ Z : Ctx B} → (t : Thin D Z) → (d : Command ⟨B,P₁,E₁⟩ D Γ) → (ρ : Env M.ValBase Γ) →
      rel ((d.mapSig h).evalIn M t ρ) (d.evalIn (h.pull M) t ρ)
    | _, _, _, t, .loop p w k, ρ => by
      dsimp only [Command.mapSig, Command.evalIn]
      rw [p.eval_mapSig h M]
      exact ok.iteration (k.eval_mapSig_of_congr (.keep t) (w.split ρ).2) _
    | _, _, _, t, .cut p w k, ρ => by
      dsimp only [Command.mapSig, Command.evalIn]
      rw [p.eval_mapSig h M]
      exact k.eval_mapSig_of_congr t (w.split ρ).2 _
    | _, _, _, t, .perform op p w k, ρ => by
      dsimp only [Command.mapSig, Command.evalIn]
      rw [p.eval_mapSig h M]
      exact ok.request (h.eff op) _ (k.eval_mapSig_of_congr t (w.split ρ).2)
    | _, _, _, t, .join d u w k, ρ => ok.joinStep (d.eval_mapSig_of_congr (.keep (u.thinLeft.comp t)) (w.split ρ).1)
        (k.eval_mapSig_of_congr (u.thinRight.comp t) (w.split ρ).2)
end

end

variable (M : LawfulElgotModel.{s,p₂,e₂,v,c} ⟨B,P₂,E₂⟩)

theorem Consumer.eval_mapSig {A D Γ} (k : Consumer ⟨B,P₁,E₁⟩ A D Γ)
    (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel ((k.mapSig h).eval M.toElgotModel ρ x) (k.eval (h.pull M.toElgotModel) ρ x) :=
  k.eval_mapSig_of_congr h M.toElgotModel M.Rel
    ⟨M.refl, resumeCongr M.toLawfulModel, M.effOpCongr, M.iterCongr⟩ (.id _) ρ x

theorem Command.eval_mapSig {D Γ} (d : Command ⟨B,P₁,E₁⟩ D Γ) (ρ : Env M.ValBase Γ) :
    M.Rel ((d.mapSig h).eval M.toElgotModel ρ) (d.eval (h.pull M.toElgotModel) ρ) :=
  d.eval_mapSig_of_congr h M.toElgotModel M.Rel
    ⟨M.refl, resumeCongr M.toLawfulModel, M.effOpCongr, M.iterCongr⟩ (.id _) ρ

end Mapping

namespace Sig
open Container

/-! The two summands form one Bool-indexed family of containers. As in
`Container.sigma`, they share a shape universe. The pure symbol universes
remain independent since only requests contribute to the shapes. -/

variable {E₁ : Ty B → Ty B → Type e} {E₂ : Ty B → Ty B → Type e}
  {R : Type r} {E : Type err}

def parts (P₁ : Ty B → Ty B → Type p₁) (E₁ : Ty B → Ty B → Type e)
    (P₂ : Ty B → Ty B → Type p₂) (E₂ : Ty B → Ty B → Type e) (V : B → Type v) :
    Bool → Container.{max s e v, v}
  | false => Sequent.Eff ⟨B,P₁,E₁⟩ V
  | true => Sequent.Eff ⟨B,P₂,E₂⟩ V

/-- Move the symbol tag to the container index. Arguments, result types,
and replies are unchanged. -/
def sumRequests : Container.Hom (Sequent.Eff (sum P₁ E₁ P₂ E₂) V)
    (Container.sigma (parts P₁ E₁ P₂ E₂ V)) where
  shape
    | ⟨.inl op,x⟩ => ⟨false, ⟨op,x⟩⟩
    | ⟨.inr op,x⟩ => ⟨true, ⟨op,x⟩⟩
  position
    | ⟨.inl _,_⟩ => id
    | ⟨.inr _,_⟩ => id

variable {m₁ : Machine (Sequent.Eff ⟨B,P₁,E₁⟩ V) R E}
  {m₂ : Machine (Sequent.Eff ⟨B,P₂,E₂⟩ V) R E}
  {r₁ : DepPoly.{_,_,w,z} ((Sequent.Eff ⟨B,P₁,E₁⟩ V).runtime R E)}
  {r₂ : DepPoly.{_,_,w,z} ((Sequent.Eff ⟨B,P₂,E₂⟩ V).runtime R E)}

private def machines (m₁ : Machine (Sequent.Eff ⟨B,P₁,E₁⟩ V) R E)
    (m₂ : Machine (Sequent.Eff ⟨B,P₂,E₂⟩ V) R E) :
    (j : Bool) → Machine (parts P₁ E₁ P₂ E₂ V j) R E
  | false => m₁
  | true => m₂

private def specs (r₁ : DepPoly.{_,_,w,z} ((Sequent.Eff ⟨B,P₁,E₁⟩ V).runtime R E))
    (r₂ : DepPoly.{_,_,w,z} ((Sequent.Eff ⟨B,P₂,E₂⟩ V).runtime R E)) :
    (j : Bool) → DepPoly.{_,_,w,z} ((parts P₁ E₁ P₂ E₂ V j).runtime R E)
  | false => r₁
  | true => r₂

def sumMachine (m₁ : Machine (Sequent.Eff ⟨B,P₁,E₁⟩ V) R E)
    (m₂ : Machine (Sequent.Eff ⟨B,P₂,E₂⟩ V) R E) :
    Machine (Sequent.Eff (sum P₁ E₁ P₂ E₂) V) R E := by
  let m := Machine.copair (machines m₁ m₂)
  rintro ⟨⟨op,x⟩,s⟩
  cases op with
  | inl f => exact m (⟨false,⟨f,x⟩⟩,s)
  | inr g => exact m (⟨true,⟨g,x⟩⟩,s)

def sumSpec (r₁ : DepPoly.{_,_,w,z} ((Sequent.Eff ⟨B,P₁,E₁⟩ V).runtime R E))
    (r₂ : DepPoly.{_,_,w,z} ((Sequent.Eff ⟨B,P₂,E₂⟩ V).runtime R E)) :
    DepPoly.{_,_,w,z} ((Sequent.Eff (sum P₁ E₁ P₂ E₂) V).runtime R E) where
  Pre a := (DepPoly.sigmaRuntime (specs r₁ r₂)).Pre (sumRequests.shape a.1,a.2)
  Post := by
    let p := DepPoly.sigmaRuntime (specs r₁ r₂)
    rintro ⟨⟨op,x⟩,s⟩
    cases op with
    | inl f => exact p.Post (⟨false,⟨f,x⟩⟩,s)
    | inr g => exact p.Post (⟨true,⟨g,x⟩⟩,s)

def sumEvidence (ev₁ : Evidence r₁ m₁) (ev₂ : Evidence r₂ m₂) :
    Evidence (sumSpec r₁ r₂) (sumMachine m₁ m₂) := by
  let ev := Evidence.copair (t := specs r₁ r₂) (m := machines m₁ m₂)
    (fun j => by cases j; exact ev₁; exact ev₂)
  rintro ⟨⟨op,x⟩,s⟩
  cases op with
  | inl f => exact ev (⟨false,⟨f,x⟩⟩,s)
  | inr g => exact ev (⟨true,⟨g,x⟩⟩,s)

def sumLocal [PRSA R] {Bad : E → Type b} (l₁ : m₁.Local Bad) (l₂ : m₂.Local Bad) :
    (sumMachine m₁ m₂).Local Bad := by
  let loc : (Machine.copair (machines m₁ m₂)).Local Bad := Machine.Local.copair (ms := machines m₁ m₂) (Bad := Bad)
    (fun j => by cases j; exact l₁; exact l₂)
  rintro _ _ _ σ ⟨op,x⟩
  cases op with
  | inl f => exact loc σ ⟨false,⟨f,x⟩⟩
  | inr g => exact loc σ ⟨true,⟨g,x⟩⟩

end Sig
end Sonatina.Sequent
