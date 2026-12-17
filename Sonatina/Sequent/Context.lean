import Sonatina.Sequent

/-!
# Rewriting beneath sequent binders

A frame stores the siblings and routing witness for one step from a hole
to its parent. A stack of frames can change judgment, exit interface and
support at each step. A replacement using fewer inputs tightens that same
path, leaving the siblings untouched.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent
open Prelude Binding

universe s p e v c

variable {L : Sig.{s,p,e}}

/-- The judgments that can contain commands or consumers. -/
inductive Judgment (L : Sig) where
  | cmd (D : Ctx L.Base)
  | cns (A : Ty L.Base) (D : Ctx L.Base)

@[reducible] def Judgment.Term : Judgment L → Ctx L.Base → Type (max s p e)
  | .cmd D => Command L D
  | .cns A D => Consumer L A D

/-- Inner judgment and support first, then the judgment and support of the parent. -/
inductive Frame (L : Sig.{s,p,e}) : Judgment L → Ctx L.Base → Judgment L → Ctx L.Base → Type (max s p e) where
  | cut {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Frame L (.cns A D) Δ (.cmd D) Θ
  | perform {A B D Γ Δ Θ} : L.Eff A B → Producer L A Γ → Cover Γ Δ Θ →
      Frame L (.cns B D) Δ (.cmd D) Θ
  | joinLeft {A D Γ Δ Θ} : Cover Γ Δ Θ → Consumer L A D Δ →
      Frame L (.cmd (A :: D)) Γ (.cmd D) Θ
  | joinRight {A D Γ Δ Θ} : Command L (A :: D) Γ → Cover Γ Δ Θ →
      Frame L (.cns A D) Δ (.cmd D) Θ
  | loop {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ →
      Frame L (.cns A (A :: D)) Δ (.cmd D) Θ
  | muTilde {A D Γ} : Frame L (.cmd D) (A :: Γ) (.cns A D) Γ
  | drop {A D Γ} : Frame L (.cmd D) Γ (.cns A D) Γ
  | split {A B D Γ P} : Thin P [A, B] →
      Frame L (.cmd D) (P ++ Γ) (.cns (.tensor A B) D) Γ
  | caseLeft {A B D Γ Δ Θ} : Cover Γ Δ Θ → Consumer L B D Δ →
      Frame L (.cns A D) Γ (.cns (.sum A B) D) Θ
  | caseRight {A B D Γ Δ Θ} : Consumer L A D Γ → Cover Γ Δ Θ →
      Frame L (.cns B D) Δ (.cns (.sum A B) D) Θ

variable {I J K : Judgment L} {Γ Δ Θ : Ctx L.Base}

def Frame.plug : Frame L I Γ J Δ → I.Term Γ → J.Term Δ
  | .cut p w, k => Command.cut p w k
  | .perform op p w, k => Command.perform op p w k
  | .joinLeft w k, d => Command.join d w k
  | .joinRight d w, k => Command.join d w k
  | .loop p w, k => Command.loop p w k
  | .muTilde, d => Consumer.muTilde d
  | .drop, d => Consumer.drop d
  | .split m, d => Consumer.split m d
  | .caseLeft w r, l => Consumer.caseSum l w r
  | .caseRight l w, r => Consumer.caseSum l w r

def Frame.plugThinned : Frame L I Γ J Δ → Thinned I.Term Γ → Thinned J.Term Δ
  | .cut p w, k =>
    let a := w.thinR k.thin
    ⟨_, a.2.1, Command.cut p a.2.2 k.term⟩
  | .perform op p w, k =>
    let a := w.thinR k.thin
    ⟨_, a.2.1, Command.perform op p a.2.2 k.term⟩
  | .joinLeft w k, d =>
    let a := w.thinL d.thin
    ⟨_, a.2.1, Command.join d.term a.2.2 k⟩
  | .joinRight d w, k =>
    let a := w.thinR k.thin
    ⟨_, a.2.1, Command.join d a.2.2 k.term⟩
  | .loop p w, k =>
    let a := w.thinR k.thin
    ⟨_, a.2.1, Command.loop p a.2.2 k.term⟩
  | .muTilde, d => bindOne d
  | .drop, d => ⟨_, d.thin, Consumer.drop d.term⟩
  | .split m, d => bindPair m d
  | .caseLeft w r, l =>
    let a := w.thinL l.thin
    ⟨_, a.2.1, Consumer.caseSum l.term a.2.2 r⟩
  | .caseRight l w, r =>
    let a := w.thinR r.thin
    ⟨_, a.2.1, Consumer.caseSum l a.2.2 r.term⟩

/-- Compare on every environment and, for consumers, every incoming value.
The target runs on the restriction to its surviving support. -/
def Judgment.Agrees (M : LawfulElgotModel.{s,p,e,v,c} L) :
    (I : Judgment L) → I.Term Γ → Thinned I.Term Γ → Prop
  | .cmd _, d, t => ∀ ρ,
      M.Rel (d.eval M.toElgotModel ρ) (t.term.eval M.toElgotModel (t.thin.select ρ))
  | .cns _ _, k, t => ∀ ρ x,
      M.Rel (k.eval M.toElgotModel ρ x) (t.term.eval M.toElgotModel (t.thin.select ρ) x)

variable (M : LawfulElgotModel.{s,p,e,v,c} L)

theorem Frame.plugThinnedCongr (f : Frame L I Γ J Δ) {x : I.Term Γ} {y : Thinned I.Term Γ}
    (h : I.Agrees M x y) : J.Agrees M (f.plug x) (f.plugThinned y) := by
  cases f with
  | cut p w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval]
    rw [Cover.selectThinR]
    exact h _ _
  | perform op p w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval]
    rw [Cover.selectThinR]
    exact M.effOpCongr _ _ (h _)
  | joinLeft w k =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval]
    rw [Cover.selectThinL]
    exact resumeCongr M.toLawfulModel (h _) (fun _ => M.refl _)
  | joinRight d w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval]
    rw [Cover.selectThinR]
    exact resumeCongr M.toLawfulModel (M.refl _) (h _)
  | loop p w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval]
    rw [Cover.selectThinR]
    exact M.iterCongr (h _) _
  | muTilde =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval]
    rw [bindOne_sound]
    exact h _
  | drop => exact fun ρ _ => h ρ
  | split m =>
    intro ρ ⟨a, b⟩
    dsimp only [plug, plugThinned, Consumer.eval]
    rw [bindPair_sound]
    exact h _
  | caseLeft w r =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval]
    rw [Cover.selectThinL]
    cases a with
    | inl x => exact h _ x
    | inr _ => exact M.refl _
  | caseRight l w =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval]
    rw [Cover.selectThinR]
    cases a with
    | inl _ => exact M.refl _
    | inr x => exact h _ x

/-- Exact plugs use the original routing witnesses. The more general
operation recovers precisely those witnesses on an unchanged support. -/
theorem Frame.plugThinned_full (f : Frame L I Γ J Δ) (x : I.Term Γ) :
    f.plugThinned (.full x) = .full (f.plug x) := by
  cases f with
  | muTilde | drop => rfl
  | split m =>
    cases m with
    | keep t =>
      cases t with
      | keep t => cases t; rfl
      | skip t => cases t; rfl
    | skip t =>
      cases t with
      | keep t => cases t; rfl
      | skip t => cases t; rfl
  | _ =>
    dsimp only [plugThinned, Thinned.full, Cover.thinL, Cover.thinR]
    rw [Thin.idComp, Cover.coprod]
    rfl

/-- A path from an inner hole to the root. -/
inductive Context (L : Sig.{s,p,e}) (I : Judgment L) (Γ : Ctx L.Base) :
    Judgment L → Ctx L.Base → Type (max s p e) where
  | hole : Context L I Γ I Γ
  | push {J Δ K Θ} : Context L I Γ J Δ → Frame L J Δ K Θ → Context L I Γ K Θ

namespace Context

def comp (inner : Context L I Γ J Δ) : {K : Judgment L} → {Θ : Ctx L.Base} →
    Context L J Δ K Θ → Context L I Γ K Θ
  | _, _, .hole => inner
  | _, _, .push k f => .push (inner.comp k) f

def plug {J : Judgment L} {Δ : Ctx L.Base} (k : Context L I Γ J Δ) (x : I.Term Γ) : J.Term Δ :=
  match k with
  | .hole => x
  | .push k f => f.plug (k.plug x)

def plugThinned {J : Judgment L} {Δ : Ctx L.Base} (k : Context L I Γ J Δ) (x : Thinned I.Term Γ) : Thinned J.Term Δ :=
  match k with
  | .hole => x
  | .push k f => f.plugThinned (k.plugThinned x)

theorem plug_comp (inner : Context L I Γ J Δ) (outer : Context L J Δ K Θ) (x : I.Term Γ) :
    (inner.comp outer).plug x = outer.plug (inner.plug x) := by
  induction outer with
  | hole => rfl
  | push _ f ih => exact congrArg f.plug ih

theorem plugThinned_full (k : Context L I Γ J Δ) (x : I.Term Γ) :
    k.plugThinned (.full x) = .full (k.plug x) := by
  induction k with
  | hole => rfl
  | push _ f ih => exact (congrArg f.plugThinned ih).trans (f.plugThinned_full _)

theorem plugThinnedCongr (k : Context L I Γ J Δ) {x : I.Term Γ} {y : Thinned I.Term Γ}
    (h : I.Agrees M x y) : J.Agrees M (k.plug x) (k.plugThinned y) := by
  induction k with
  | hole => exact h
  | push _ f ih => exact f.plugThinnedCongr M ih

end Context

def Judgment.Equivalent (M : LawfulElgotModel.{s,p,e,v,c} L) :
    (I : Judgment L) → I.Term Γ → I.Term Γ → Prop
  | .cmd _, d, e => ∀ ρ, M.Rel (d.eval M.toElgotModel ρ) (e.eval M.toElgotModel ρ)
  | .cns _ _, k, l => ∀ ρ x, M.Rel (k.eval M.toElgotModel ρ x) (l.eval M.toElgotModel ρ x)

private theorem agrees_full {x y : I.Term Γ} :
    I.Agrees M x (.full y) ↔ I.Equivalent M x y := by
  cases I <;> constructor <;> intro h ρ <;>
    have hr := h ρ <;>
    dsimp only [Thinned.full] at hr ⊢ <;>
    first | rw [Thin.selectId] at hr; exact hr | rw [Thin.selectId]; exact hr

/-- Any law valid at all inputs of a command or consumer is valid in
every enclosing stack of syntactic frames in the same model. -/
theorem Context.plugCongr (k : Context L I Γ J Δ) {x y : I.Term Γ}
    (h : I.Equivalent M x y) : J.Equivalent M (k.plug x) (k.plug y) := by
  have r := k.plugThinnedCongr M ((agrees_full M).mpr h)
  rw [k.plugThinned_full] at r
  exact (agrees_full M).mp r

end Sonatina.Sequent
