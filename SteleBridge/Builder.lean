import SteleBridge.Certify

/-!
# Evaluating scoped builders

The equations recover evaluation in the ambient environment after the
builder has computed the exact support of each child. They hold for both
ordinary execution and the static first-store monitor, at every fuel depth.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Builder

open Prelude Sonatina.Binding Sonatina.Sequent Sonatina.Frontend
open Frontend.Stele

export Frontend.Stele.Internal (Ctx)

variable {Γ D Δ : Ctx} {A B : Sonatina.Sequent.Ty Unit}
  {E : Type} (m : Container.Machine (Eff L V) State E)

def prod (p : TProd L A Γ) (ρ : Env V Γ) : Val V A :=
  p.term.evalVal V ops (p.thin.select ρ)

def cmd (d : TCmd L D Γ) (ρ : Env V Γ) : Fuel.Run State E (ExitVal V D) :=
  d.term.eval (ElgotModel.fuel m ops) (d.thin.select ρ)

def cons (k : TCons L A D Γ) (ρ : Env V Γ) (x : Val V A) : Fuel.Run State E (ExitVal V D) :=
  k.term.eval (ElgotModel.fuel m ops) (k.thin.select ρ) x

@[simp] theorem lookup_embed (i : Thin Γ Δ) (x : Elem A Γ) (ρ : Env V Δ) :
    All.lookup ρ (i.embed x) = All.lookup (i.select ρ) x := by
  induction i with
  | nil => cases x
  | keep _ ih =>
    cases x with
    | here => rfl
    | there j => exact ih j ρ.2
  | skip _ ih => exact ih x ρ.2

@[simp] theorem prod_var (i : Elem A Γ) (ρ : Env V Γ) :
    prod (var i) ρ = All.lookup ρ i := by
  induction i with
  | here => rfl
  | there i ih => exact ih ρ.2

@[simp] theorem prod_rename (i : Thin Γ Δ) (p : TProd L A Γ) (ρ : Env V Δ) :
    prod (rename i p) ρ = prod p (i.select ρ) := by
  unfold prod rename
  exact congrArg (p.term.evalVal V ops) (Thin.selectComp _ _ _)

@[simp] theorem prod_weaken (p : TProd L A Γ) (ρ : Env V (B :: Γ)) :
    prod (weaken p) ρ = prod p ρ.2 := rfl

@[simp] theorem prod_unit (ρ : Env V Γ) :
    prod unit ρ = ⟨⟩ := rfl

@[simp] theorem prod_const (op : L.Pure .one A) (ρ : Env V Γ) :
    prod (const op) ρ = ops op ⟨⟩ := rfl

@[simp] theorem prod_lit (n : Nat) (ρ : Env V Γ) :
    prod (Internal.lit n) ρ = Sonatina.wrap256 n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp] theorem prod_prim (op : L.Pure A B) (p : TProd L A Γ) (ρ : Env V Γ) :
    prod (prim op p) ρ = ops op (prod p ρ) := rfl

@[simp] theorem prod_pair (p : TProd L A Γ) (q : TProd L B Γ) (ρ : Env V Γ) :
    prod (pair p q) ρ = (prod p ρ, prod q ρ) := by
  exact congrArg (fun r => (p.term.evalVal V ops r.1, q.term.evalVal V ops r.2))
    (Thin.selectCoprod p.thin q.thin ρ)

@[simp] theorem prod_inl (p : TProd L A Γ) (ρ : Env V Γ) :
    prod (inl (B := B) p) ρ = .inl (prod p ρ) := rfl

@[simp] theorem prod_inr (p : TProd L B Γ) (ρ : Env V Γ) :
    prod (inr (A := A) p) ρ = .inr (prod p ρ) := rfl

@[simp] theorem cons_covar (i : Elem A D) (ρ : Env V Γ) (x : Val V A) :
    cons m (covar i) ρ x = Fuel.ret (ExitVal.inject i x) := rfl

@[simp] theorem cons_rename (i : Thin Γ Δ) (k : TCons L A D Γ) (ρ : Env V Δ) (x : Val V A) :
    cons m (rename i k) ρ x = cons m k (i.select ρ) x := by
  exact congrArg (fun env => k.term.eval (ElgotModel.fuel m ops) env x) (Thin.selectComp _ _ _)

@[simp] theorem cons_absurd (ρ : Env V Γ) (x : Val V .zero) :
    cons m (D := D) Sonatina.Frontend.absurd ρ x = PEmpty.elim x := by cases x

@[simp] theorem cons_bind (d : TCmd L D (A :: Γ)) (ρ : Env V Γ) (x : Val V A) :
    cons m (Sonatina.Frontend.bind d) ρ x = cmd m d (x,ρ) :=
  bindOne_sound (ElgotModel.fuel m ops) d ρ x

theorem cons_bind_fn (d : TCmd L D (A :: Γ)) (ρ : Env V Γ) :
    cons m (Sonatina.Frontend.bind d) ρ = fun x => cmd m d (x,ρ) := by
  obtain ⟨_,i,d⟩ := d
  cases i <;> rfl

@[simp] theorem cons_drop (d : TCmd L D Γ) (ρ : Env V Γ) (x : Val V A) :
    cons m (drop d) ρ x = cmd m d ρ := rfl

@[simp] theorem cons_splitPair (d : TCmd L D (A :: B :: Γ)) (ρ : Env V Γ)
    (x : Val V (.tensor A B)) :
    cons m (splitPair d) ρ x = cmd m d (x.1,x.2,ρ) :=
  bindPair_sound (ElgotModel.fuel m ops) (.id [A,B]) d ρ x.1 x.2

@[simp] theorem cons_caseSum (l : TCons L A D Γ) (r : TCons L B D Γ) (ρ : Env V Γ)
    (x : Val V (.sum A B)) :
    cons m (caseSum l r) ρ x = Sum.elim (cons m l ρ) (cons m r ρ) x := by
  exact congrArg (fun f => Sum.elim (l.term.eval (ElgotModel.fuel m ops) f.1)
    (r.term.eval (ElgotModel.fuel m ops) f.2) x) (Thin.selectCoprod l.thin r.thin ρ)

@[simp] theorem cmd_cut (p : TProd L A Γ) (k : TCons L A D Γ) (ρ : Env V Γ) :
    cmd m (cut p k) ρ = cons m k ρ (prod p ρ) := by
  exact congrArg (fun f => k.term.eval (ElgotModel.fuel m ops) f.2 (p.term.evalVal V ops f.1))
    (Thin.selectCoprod p.thin k.thin ρ)

@[simp] theorem cmd_rename (i : Thin Γ Δ) (d : TCmd L D Γ) (ρ : Env V Δ) :
    cmd m (rename i d) ρ = cmd m d (i.select ρ) := by
  exact congrArg (d.term.eval (ElgotModel.fuel m ops)) (Thin.selectComp _ _ _)

@[simp] theorem cmd_letBind (p : TProd L A Γ) (d : TCmd L D (A :: Γ)) (ρ : Env V Γ) :
    cmd m (letBind p d) ρ = cmd m d (prod p ρ,ρ) := by
  rw [letBind, cmd_cut, cons_bind]

@[simp] theorem cmd_perform (op : L.Eff A B) (p : TProd L A Γ) (k : TCons L B D Γ)
    (ρ : Env V Γ) :
    cmd m (perform op p k) ρ = Fuel.request (R := State) (X := Val V B) (E := E) (fun s => m (⟨op, prod p ρ⟩,s)) (cons m k ρ) := by
  exact congrArg (fun f => Fuel.request (R := State) (X := Val V B) (E := E) (fun s => m (⟨op,p.term.evalVal V ops f.1⟩,s))
    (k.term.eval (ElgotModel.fuel m ops) f.2)) (Thin.selectCoprod p.thin k.thin ρ)

@[simp] theorem cmd_join (d : TCmd L (A :: D) Γ) (k : TCons L A D Γ) (ρ : Env V Γ) :
    cmd m (join d k) ρ = Fuel.bind (cmd m d ρ) (Sum.elim (cons m k ρ) Fuel.ret) := by
  exact congrArg (fun f => resume (A := A) (D := D) (ElgotModel.fuel m ops).toModel
    (d.term.eval (ElgotModel.fuel m ops) f.1) (k.term.eval (ElgotModel.fuel m ops) f.2))
    (Thin.selectCoprod d.thin k.thin ρ)

@[simp] theorem cmd_loop (p : TProd L A Γ) (k : TCons L A (A :: D) Γ) (ρ : Env V Γ) :
    cmd m (loop p k) ρ = Fuel.iter (cons m k ρ) (prod p ρ) := by
  exact congrArg (fun f => Fuel.iter (k.term.eval (ElgotModel.fuel m ops) f.2) (p.term.evalVal V ops f.1))
    (Thin.selectCoprod p.thin k.thin ρ)

@[simp] theorem cmd_branch (b : TProd L Bit Γ) (yes no : TCmd L D Γ) (ρ : Env V Γ) :
    cmd m (branch b yes no) ρ =
      Sum.elim (fun _ => cmd m no ρ) (fun _ => cmd m yes ρ) (prod b ρ) := by
  rw [branch, cmd_cut, cons_caseSum]
  rfl

/-- The first component indicates inverted branch polarity. -/
def test (b : Bool × TProd L Bit Γ) (ρ : Env V Γ) : Bool :=
  Sum.elim (fun _ => b.1) (fun _ => !b.1) (prod b.2 ρ)

private theorem choose_true {X : Type} (x : Val V Bit) (a b : X) :
    Sum.elim (fun _ => a) (fun _ => b) x =
      if Sum.elim (fun _ => true) (fun _ => false) x then a else b := by
  cases x <;> rfl

private theorem choose_false {X : Type} (x : Val V Bit) (a b : X) :
    Sum.elim (fun _ => b) (fun _ => a) x =
      if Sum.elim (fun _ => false) (fun _ => true) x then a else b := by
  cases x <;> rfl

@[simp] theorem cmd_choose (b : Bool × TProd L Bit Γ) (yes no : TCmd L D Γ) (ρ : Env V Γ) :
    cmd m (Internal.choose b yes no) ρ = if test b ρ then cmd m yes ρ else cmd m no ρ := by
  rcases b with ⟨_|_,p⟩ <;> dsimp only [Internal.choose, test] <;>
    rw [cmd_branch]
  · exact choose_false (prod p ρ) _ _
  · exact choose_true (prod p ρ) _ _

@[simp] theorem cmd_call (op : L.Eff A B) (p : TProd L A Γ) (d : TCmd L D (B :: Γ))
    (ρ : Env V Γ) :
    cmd m (call op p d) ρ =
      Fuel.request (R := State) (X := Val V B) (E := E) (fun s => m (⟨op,prod p ρ⟩,s)) (fun x => cmd m d (x,ρ)) := by
  rw [call, cmd_perform]
  rw [cons_bind_fn]

@[simp] theorem cmd_returnVal (p : TProd L A Γ) (ρ : Env V Γ) :
    cmd m (returnVal (D := D) p) ρ = Fuel.ret (.inl (prod p ρ)) := by
  rw [returnVal, cmd_cut, cons_covar]
  rfl

@[simp] theorem cmd_closed (d : TCmd L D []) :
    d.closed.eval (ElgotModel.fuel m ops) ⟨⟩ = cmd m d ⟨⟩ := by
  obtain ⟨_,i,d⟩ := d
  cases i
  rfl

end SteleBridge.Builder
