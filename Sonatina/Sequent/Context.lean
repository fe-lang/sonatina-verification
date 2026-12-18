import Sonatina.Sequent

/-!
# Rewriting beneath sequent binders

A frame stores the siblings and routing witness for one step from a hole
to its parent. A stack of frames can change judgment, exit interface and
support at each step. A replacement using fewer inputs or exits tightens that same
path, leaving the siblings untouched.
-/

set_option autoImplicit false
namespace Sonatina.Sequent
open Prelude Binding

universe s p e v c

variable {L : Sig.{s,p,e}}

/-- The judgments that can contain commands or consumers. -/
inductive Judgment (L : Sig) where
  | cmd (D : Ctx L.Base)
  | cns (A : Ty L.Base) (D : Ctx L.Base)

@[reducible] def Judgment.Form : Judgment L → Ctx L.Base → Ctx L.Base → Type (max s p e)
  | .cmd _ => Command L
  | .cns A _ => Consumer L A

@[reducible] def Judgment.exits : Judgment L → Ctx L.Base
  | .cmd D | .cns _ D => D

abbrev Judgment.Term (I : Judgment L) := I.Form I.exits
abbrev Judgment.Small (I : Judgment L) := BiThinned I.Form I.exits

/-- Inner judgment and support first, then the judgment and support of the parent. -/
inductive Frame (L : Sig.{s,p,e}) : Judgment L → Ctx L.Base → Judgment L → Ctx L.Base → Type (max s p e) where
  | cut {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Frame L (.cns A D) Δ (.cmd D) Θ
  | perform {A B D Γ Δ Θ} : L.Eff A B → Producer L A Γ → Cover Γ Δ Θ →
      Frame L (.cns B D) Δ (.cmd D) Θ
  | joinLeft {A D E F Γ Δ Θ} : Cover D E F → Cover Γ Δ Θ → Consumer L A E Δ →
      Frame L (.cmd (A :: D)) Γ (.cmd F) Θ
  | joinRight {A D E F Γ Δ Θ} : Command L (A :: D) Γ → Cover D E F → Cover Γ Δ Θ →
      Frame L (.cns A E) Δ (.cmd F) Θ
  | loop {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ →
      Frame L (.cns A (A :: D)) Δ (.cmd D) Θ
  | muTilde {A D Γ} : Frame L (.cmd D) (A :: Γ) (.cns A D) Γ
  | drop {A D Γ} : Frame L (.cmd D) Γ (.cns A D) Γ
  | split {A B D Γ P} : Thin P [A, B] →
      Frame L (.cmd D) (P ++ Γ) (.cns (.tensor A B) D) Γ
  | caseLeft {A B D E F Γ Δ Θ} : Cover D E F → Cover Γ Δ Θ → Consumer L B E Δ →
      Frame L (.cns A D) Γ (.cns (.sum A B) F) Θ
  | caseRight {A B D E F Γ Δ Θ} : Consumer L A D Γ → Cover D E F → Cover Γ Δ Θ →
      Frame L (.cns B E) Δ (.cns (.sum A B) F) Θ

variable {I J K : Judgment L} {Γ Δ Θ : Ctx L.Base}

def Frame.plug : Frame L I Γ J Δ → I.Term Γ → J.Term Δ
  | .cut p w, k => Command.cut p w k
  | .perform op p w, k => Command.perform op p w k
  | .joinLeft u w k, d => Command.join d u w k
  | .joinRight d u w, k => Command.join d u w k
  | .loop p w, k => Command.loop p w k
  | .muTilde, d => Consumer.muTilde d
  | .drop, d => Consumer.drop d
  | .split m, d => Consumer.split m d
  | .caseLeft u w r, l => Consumer.caseSum l u w r
  | .caseRight l u w, r => Consumer.caseSum l u w r

def Frame.plugThinned : Frame L I Γ J Δ → I.Small Γ → J.Small Δ
  | .cut p w, k =>
    let a := w.thinR k.thinG
    ⟨_, k.thinD, _, a.2.1, Command.cut p a.2.2 k.term⟩
  | .perform op p w, k =>
    let a := w.thinR k.thinG
    ⟨_, k.thinD, _, a.2.1, Command.perform op p a.2.2 k.term⟩
  | .joinLeft u w k, d => rejoin u w k d
  | .joinRight d u w, k =>
    let a := w.thinR k.thinG
    let b := u.thinR k.thinD
    ⟨_, b.2.1, _, a.2.1, Command.join d b.2.2 a.2.2 k.term⟩
  | .loop p w, k => reloop p w k
  | .muTilde, d =>
    let a := bindOne d.inputs
    ⟨_, d.thinD, _, a.thin, a.term⟩
  | .drop, d => ⟨_, d.thinD, _, d.thinG, Consumer.drop d.term⟩
  | .split m, d =>
    let a := bindPair m d.inputs
    ⟨_, d.thinD, _, a.thin, a.term⟩
  | .caseLeft u w r, l =>
    let a := w.thinL l.thinG
    let b := u.thinL l.thinD
    ⟨_, b.2.1, _, a.2.1, Consumer.caseSum l.term b.2.2 a.2.2 r⟩
  | .caseRight l u w, r =>
    let a := w.thinR r.thinG
    let b := u.thinR r.thinD
    ⟨_, b.2.1, _, a.2.1, Consumer.caseSum l b.2.2 a.2.2 r.term⟩

/-- Compare on every environment and, for consumers, every incoming value.
The target runs on the restriction to its surviving support. -/
def Judgment.Agrees (M : LawfulElgotModel.{s,p,e,v,c} L) :
    (I : Judgment L) → I.Term Γ → I.Small Γ → Prop
  | .cmd _, d, t => ∀ ρ,
      M.Rel (d.eval M.toElgotModel ρ) (t.term.evalIn M.toElgotModel t.thinD (t.thinG.select ρ))
  | .cns _ _, k, t => ∀ ρ x,
      M.Rel (k.eval M.toElgotModel ρ x) (t.term.evalIn M.toElgotModel t.thinD (t.thinG.select ρ) x)

variable (M : LawfulElgotModel.{s,p,e,v,c} L)

theorem Frame.plugThinnedCongr (f : Frame L I Γ J Δ) {x : I.Term Γ} {y : I.Small Γ}
    (h : I.Agrees M x y) : J.Agrees M (f.plug x) (f.plugThinned y) := by
  cases f with
  | cut p w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval, Command.evalIn]
    rw [Cover.selectThinR]
    exact h _ _
  | perform op p w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval, Command.evalIn]
    rw [Cover.selectThinR]
    exact M.effOpCongr _ _ (h _)
  | joinLeft u w k => exact rejoin_sound M (d := x) u w k y h
  | joinRight d u w =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval, Command.evalIn]
    rw [Cover.selectThinR]
    simp only [Cover.thinR, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    exact resumeCongr M.toLawfulModel (M.refl _) (Consumer.agreesIn M (k := x) (y := y) h _ _)
  | loop p w => exact reloop_sound M (k := x) p w y h
  | muTilde =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [bindOne_soundIn]
    exact h _
  | drop => exact fun ρ _ => h ρ
  | split m =>
    intro ρ ⟨a, b⟩
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [bindPair_soundIn]
    exact h _
  | caseLeft u w r =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [Cover.selectThinL]
    simp only [Cover.thinL, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    cases a with
    | inl x => exact Consumer.agreesIn M (k := _) (y := y) h _ _ x
    | inr _ => exact M.refl _
  | caseRight l u w =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [Cover.selectThinR]
    simp only [Cover.thinR, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    cases a with
    | inl _ => exact M.refl _
    | inr x => exact Consumer.agreesIn M (k := _) (y := y) h _ _ x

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
    simp only [plugThinned, BiThinned.full, rejoin, rejoin.go, reloop, reloop.go,
      Judgment.exits, Thin.id, Cover.thinL, Cover.thinR, plug]
    repeat rw [Thin.idComp, Cover.coprod]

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

def plugThinned {J : Judgment L} {Δ : Ctx L.Base} (k : Context L I Γ J Δ) (x : I.Small Γ) : J.Small Δ :=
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

theorem plugThinnedCongr (k : Context L I Γ J Δ) {x : I.Term Γ} {y : I.Small Γ}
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
    dsimp only [BiThinned.full] at hr ⊢ <;>
    first | rw [Thin.selectId] at hr; exact hr | rw [Thin.selectId]; exact hr

/-- Any law valid at all inputs of a command or consumer is valid in
every enclosing stack of syntactic frames in the same model. -/
theorem Context.plugCongr (k : Context L I Γ J Δ) {x y : I.Term Γ}
    (h : I.Equivalent M x y) : J.Equivalent M (k.plug x) (k.plug y) := by
  have r := k.plugThinnedCongr M ((agrees_full M).mpr h)
  rw [k.plugThinned_full] at r
  exact (agrees_full M).mp r

end Sonatina.Sequent
