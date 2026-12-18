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
  | cmd (Δ : Ctx L.Base)
  | cns (A : Ty L.Base) (Δ : Ctx L.Base)

@[reducible] def Judgment.Form : Judgment L → Ctx L.Base → Ctx L.Base → Type (max s p e)
  | .cmd _ => Command L
  | .cns A _ => Consumer L A

@[reducible] def Judgment.exits : Judgment L → Ctx L.Base
  | .cmd Δ | .cns _ Δ => Δ

abbrev Judgment.Term (I : Judgment L) (Γ : Ctx L.Base) := I.Form Γ I.exits
abbrev Judgment.Small (I : Judgment L) (Γ : Ctx L.Base) := BiThinned I.Form Γ I.exits

/-- Inner judgment and support first, then the judgment and support of the parent. -/
inductive Frame (L : Sig.{s,p,e}) : Judgment L → Ctx L.Base → Judgment L → Ctx L.Base → Type (max s p e) where
  | cut {A Γ Γ₁ Θ Δ} : Producer L A Γ → Cover Γ Γ₁ Θ → Frame L (.cns A Δ) Γ₁ (.cmd Δ) Θ
  | perform {A B Γ Γ₁ Θ Δ} : L.Eff A B → Producer L A Γ → Cover Γ Γ₁ Θ →
      Frame L (.cns B Δ) Γ₁ (.cmd Δ) Θ
  | joinLeft {A Γ Γ₁ Θ Δ Ω Ε} : Cover Γ Γ₁ Θ → Cover Δ Ω Ε → Consumer L A Γ₁ Ω →
      Frame L (.cmd (A :: Δ)) Γ (.cmd Ε) Θ
  | joinRight {A Γ Γ₁ Θ Δ Ω Ε} : Command L Γ (A :: Δ) → Cover Γ Γ₁ Θ → Cover Δ Ω Ε →
      Frame L (.cns A Ω) Γ₁ (.cmd Ε) Θ
  | loop {A Γ Δ} : Frame L (.cns A (A :: Δ)) Γ (.cns A Δ) Γ
  | muTilde {A Γ Δ} : Frame L (.cmd Δ) (A :: Γ) (.cns A Δ) Γ
  | drop {A Γ Δ} : Frame L (.cmd Δ) Γ (.cns A Δ) Γ
  | splitBoth {A B Γ Δ} : Frame L (.cmd Δ) (A :: B :: Γ) (.cns (.tensor A B) Δ) Γ
  | splitFst {A B Γ Δ} : Frame L (.cmd Δ) (A :: Γ) (.cns (.tensor A B) Δ) Γ
  | splitSnd {A B Γ Δ} : Frame L (.cmd Δ) (B :: Γ) (.cns (.tensor A B) Δ) Γ
  | caseLeft {A B Γ Γ₁ Θ Δ Ω Ε} : Cover Γ Γ₁ Θ → Cover Δ Ω Ε → Consumer L B Γ₁ Ω →
      Frame L (.cns A Δ) Γ (.cns (.sum A B) Ε) Θ
  | caseRight {A B Γ Γ₁ Θ Δ Ω Ε} : Consumer L A Γ Δ → Cover Γ Γ₁ Θ → Cover Δ Ω Ε →
      Frame L (.cns B Ω) Γ₁ (.cns (.sum A B) Ε) Θ

variable {I J K : Judgment L} {Γ Γ₁ Θ : Ctx L.Base}

def Frame.plug : Frame L I Γ J Γ₁ → I.Term Γ → J.Term Γ₁
  | .cut p w, k => Command.cut p w k
  | .perform op p w, k => Command.perform op p w k
  | .joinLeft w u k, d => Command.join d w u k
  | .joinRight d w u, k => Command.join d w u k
  | .loop, k => Consumer.loop k
  | .muTilde, d => Consumer.muTilde d
  | .drop, d => Consumer.drop d
  | .splitBoth, d => Consumer.splitBoth d
  | .splitFst, d => Consumer.splitFst d
  | .splitSnd, d => Consumer.splitSnd d
  | .caseLeft w u r, l => Consumer.caseSum l w u r
  | .caseRight l w u, r => Consumer.caseSum l w u r

def Frame.plugThinned : Frame L I Γ J Γ₁ → I.Small Γ → J.Small Γ₁
  | .cut p w, k =>
    let a := w.thinR k.thinΓ
    ⟨_, a.2.1, _, k.thinΔ, Command.cut p a.2.2 k.term⟩
  | .perform op p w, k =>
    let a := w.thinR k.thinΓ
    ⟨_, a.2.1, _, k.thinΔ, Command.perform op p a.2.2 k.term⟩
  | .joinLeft w u k, d => rejoin u w k d
  | .joinRight d w u, k =>
    let a := w.thinR k.thinΓ
    let b := u.thinR k.thinΔ
    ⟨_, a.2.1, _, b.2.1, Command.join d a.2.2 b.2.2 k.term⟩
  | .loop, k => reloop k
  | .muTilde, d =>
    let a := bindOne d.inputs
    ⟨_, a.thin, _, d.thinΔ, a.term⟩
  | .drop, d => ⟨_, d.thinΓ, _, d.thinΔ, Consumer.drop d.term⟩
  | .splitBoth, d =>
    let a := bindPair d.inputs
    ⟨_, a.thin, _, d.thinΔ, a.term⟩
  | .splitFst, d =>
    let a := bindFst d.inputs
    ⟨_, a.thin, _, d.thinΔ, a.term⟩
  | .splitSnd, d =>
    let a := bindSnd d.inputs
    ⟨_, a.thin, _, d.thinΔ, a.term⟩
  | .caseLeft w u r, l =>
    let a := w.thinL l.thinΓ
    let b := u.thinL l.thinΔ
    ⟨_, a.2.1, _, b.2.1, Consumer.caseSum l.term a.2.2 b.2.2 r⟩
  | .caseRight l w u, r =>
    let a := w.thinR r.thinΓ
    let b := u.thinR r.thinΔ
    ⟨_, a.2.1, _, b.2.1, Consumer.caseSum l a.2.2 b.2.2 r.term⟩

/-- Compare on every environment and, for consumers, every incoming value.
The target runs on the restriction to its surviving support. -/
def Judgment.Agrees (M : LawfulElgotModel.{s,p,e,v,c} L) :
    (I : Judgment L) → I.Term Γ → I.Small Γ → Prop
  | .cmd _, d, t => ∀ ρ,
      M.Rel (d.eval M.toElgotModel ρ) (t.term.evalIn M.toElgotModel t.thinΔ (t.thinΓ.select ρ))
  | .cns _ _, k, t => ∀ ρ x,
      M.Rel (k.eval M.toElgotModel ρ x) (t.term.evalIn M.toElgotModel t.thinΔ (t.thinΓ.select ρ) x)

variable (M : LawfulElgotModel.{s,p,e,v,c} L)

theorem Frame.plugThinnedCongr (f : Frame L I Γ J Γ₁) {x : I.Term Γ} {y : I.Small Γ}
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
  | joinLeft w u k => exact rejoin_sound M (d := x) u w k y h
  | joinRight d w u =>
    intro ρ
    dsimp only [plug, plugThinned, Command.eval, Command.evalIn]
    rw [Cover.selectThinR]
    simp only [Cover.thinR, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    exact resumeCongr M.toLawfulModel (M.refl _) (Consumer.agreesIn M (k := x) (y := y) h _ _)
  | loop => exact reloop_sound M (k := x) y h
  | muTilde =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [bindOne_soundIn]
    exact h _
  | drop => exact fun ρ _ => h ρ
  | splitBoth =>
    intro ρ ⟨a, b⟩
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [bindPair_soundIn]
    exact h _
  | splitFst =>
    intro ρ ⟨a, b⟩
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [bindFst_soundIn]
    exact h _
  | splitSnd =>
    intro ρ ⟨a, b⟩
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [bindSnd_soundIn]
    exact h _
  | caseLeft w u r =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [Cover.selectThinL]
    simp only [Cover.thinL, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    cases a with
    | inl x => exact Consumer.agreesIn M (k := _) (y := y) h _ _ x
    | inr _ => exact M.refl _
  | caseRight l w u =>
    intro ρ a
    dsimp only [plug, plugThinned, Consumer.eval, Consumer.evalIn]
    rw [Cover.selectThinR]
    simp only [Cover.thinR, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    cases a with
    | inl _ => exact M.refl _
    | inr x => exact Consumer.agreesIn M (k := _) (y := y) h _ _ x

/-- Exact plugs use the original routing witnesses. The more general
operation recovers precisely those witnesses on an unchanged support. -/
theorem Frame.plugThinned_full (f : Frame L I Γ J Γ₁) (x : I.Term Γ) :
    f.plugThinned (.full x) = .full (f.plug x) := by
  cases f with
  | muTilde | drop | splitBoth | splitFst | splitSnd | loop => rfl
  | _ =>
    simp only [plugThinned, BiThinned.full, rejoin, rejoin.go,
      Judgment.exits, Thin.id, Cover.thinL, Cover.thinR, plug]
    repeat rw [Thin.idComp, Cover.coprod]

/-- A path from an inner hole to the root. -/
inductive Context (L : Sig.{s,p,e}) (I : Judgment L) (Γ : Ctx L.Base) :
    Judgment L → Ctx L.Base → Type (max s p e) where
  | hole : Context L I Γ I Γ
  | push {J Γ₁ K Θ} : Context L I Γ J Γ₁ → Frame L J Γ₁ K Θ → Context L I Γ K Θ

namespace Context

def comp (inner : Context L I Γ J Γ₁) : {K : Judgment L} → {Θ : Ctx L.Base} →
    Context L J Γ₁ K Θ → Context L I Γ K Θ
  | _, _, .hole => inner
  | _, _, .push k f => .push (inner.comp k) f

def plug {J : Judgment L} {Γ₁ : Ctx L.Base} (k : Context L I Γ J Γ₁) (x : I.Term Γ) : J.Term Γ₁ :=
  match k with
  | .hole => x
  | .push k f => f.plug (k.plug x)

def plugThinned {J : Judgment L} {Γ₁ : Ctx L.Base} (k : Context L I Γ J Γ₁) (x : I.Small Γ) : J.Small Γ₁ :=
  match k with
  | .hole => x
  | .push k f => f.plugThinned (k.plugThinned x)

theorem plug_comp (inner : Context L I Γ J Γ₁) (outer : Context L J Γ₁ K Θ) (x : I.Term Γ) :
    (inner.comp outer).plug x = outer.plug (inner.plug x) := by
  induction outer with
  | hole => rfl
  | push _ f ih => exact congrArg f.plug ih

theorem plugThinned_full (k : Context L I Γ J Γ₁) (x : I.Term Γ) :
    k.plugThinned (.full x) = .full (k.plug x) := by
  induction k with
  | hole => rfl
  | push _ f ih => exact (congrArg f.plugThinned ih).trans (f.plugThinned_full _)

theorem plugThinnedCongr (k : Context L I Γ J Γ₁) {x : I.Term Γ} {y : I.Small Γ}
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
theorem Context.plugCongr (k : Context L I Γ J Γ₁) {x y : I.Term Γ}
    (h : I.Equivalent M x y) : J.Equivalent M (k.plug x) (k.plug y) := by
  have r := k.plugThinnedCongr M ((agrees_full M).mpr h)
  rw [k.plugThinned_full] at r
  exact (agrees_full M).mp r

end Sonatina.Sequent
