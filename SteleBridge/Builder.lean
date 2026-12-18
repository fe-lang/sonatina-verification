import SteleBridge.Certify

/-!
# Evaluating scoped builders

The equations recover evaluation in the ambient environment after the
builder has computed the exact support of each child. They hold for both
ordinary execution and the static first-store monitor, at every fuel depth.
-/

set_option autoImplicit false
namespace SteleBridge.Builder

open Prelude Sonatina.Binding Sonatina.Sequent Sonatina.Frontend
open Frontend.Stele

export Frontend.Stele.Internal (Ctx)

variable {Γ Δ Γ₁ : Ctx} {A B : Sonatina.Sequent.Ty Unit}
  {E : Type} (m : Container.Machine (Eff L.Base L.Eff V) State E)

def prod (p : TProd L A Γ) (ρ : Env V Γ) : Val V A :=
  p.term.evalVal V ops (p.thin.select ρ)

def cmd (d : TCmd L Γ Δ) (ρ : Env V Γ) : Fuel.Run State E (ExitVal V Δ) :=
  d.term.evalIn (ElgotModel.fuel m ops) d.thinΔ (d.thinΓ.select ρ)

def cons (k : TCons L A Γ Δ) (ρ : Env V Γ) (x : Val V A) : Fuel.Run State E (ExitVal V Δ) :=
  k.term.evalIn (ElgotModel.fuel m ops) k.thinΔ (k.thinΓ.select ρ) x

@[simp] theorem lookup_embed (i : Thin Γ Γ₁) (x : Elem A Γ) (ρ : Env V Γ₁) :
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

@[simp] theorem prod_rename (i : Thin Γ Γ₁) (p : TProd L A Γ) (ρ : Env V Γ₁) :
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

@[simp] theorem cons_covar (i : Elem A Δ) (ρ : Env V Γ) (x : Val V A) :
    cons m (covar i) ρ x = Fuel.ret (ExitVal.inject i x) := by
  suffices eq : (singleton i).injectExit (.inl x) = ExitVal.inject (V := V) i x from
    congrArg Fuel.ret eq
  induction i with
  | here => rfl
  | there i ih => exact congrArg Sum.inr ih

@[simp] theorem cons_rename (i : Thin Γ Γ₁) (k : TCons L A Γ Δ) (ρ : Env V Γ₁) (x : Val V A) :
    cons m (renameInputs i k) ρ x = cons m k (i.select ρ) x := by
  exact congrArg (fun env => k.term.evalIn (ElgotModel.fuel m ops) k.thinΔ env x) (Thin.selectComp _ _ _)

@[simp] theorem cons_absurd (ρ : Env V Γ) (x : Val V .zero) :
    cons m (Δ := Δ) Sonatina.Frontend.absurd ρ x = PEmpty.elim x := by cases x

@[simp] theorem cons_bind (d : TCmd L (A :: Γ) Δ) (ρ : Env V Γ) (x : Val V A) :
    cons m (Sonatina.Frontend.bind d) ρ x = cmd m d (x,ρ) :=
  bindOne_soundIn (ElgotModel.fuel m ops) d.thinΔ d.inputs ρ x

theorem cons_bind_fn (d : TCmd L (A :: Γ) Δ) (ρ : Env V Γ) :
    cons m (Sonatina.Frontend.bind d) ρ = fun x => cmd m d (x,ρ) := by
  obtain ⟨_,i,_,_,d⟩ := d
  cases i <;> rfl

@[simp] theorem cons_drop (d : TCmd L Γ Δ) (ρ : Env V Γ) (x : Val V A) :
    cons m (drop d) ρ x = cmd m d ρ := rfl

@[simp] theorem cons_splitPair (d : TCmd L (A :: B :: Γ) Δ) (ρ : Env V Γ)
    (x : Val V (.tensor A B)) :
    cons m (splitPair d) ρ x = cmd m d (x.1,x.2,ρ) :=
  bindPair_soundIn (ElgotModel.fuel m ops) d.thinΔ d.inputs ρ x.1 x.2

@[simp] theorem cons_caseSum (l : TCons L A Γ Δ) (r : TCons L B Γ Δ) (ρ : Env V Γ)
    (x : Val V (.sum A B)) :
    cons m (caseSum l r) ρ x = Sum.elim (cons m l ρ) (cons m r ρ) x := by
  dsimp only [cons,caseSum,Consumer.evalIn]
  rw [Thin.coprodLeft,Thin.coprodRight,Thin.selectCoprod]
  rfl

@[simp] theorem cmd_cut (p : TProd L A Γ) (k : TCons L A Γ Δ) (ρ : Env V Γ) :
    cmd m (cut p k) ρ = cons m k ρ (prod p ρ) := by
  exact congrArg (fun f => k.term.evalIn (ElgotModel.fuel m ops) k.thinΔ f.2 (p.term.evalVal V ops f.1))
    (Thin.selectCoprod p.thin k.thin ρ)

@[simp] theorem cmd_rename (i : Thin Γ Γ₁) (d : TCmd L Γ Δ) (ρ : Env V Γ₁) :
    cmd m (renameInputs i d) ρ = cmd m d (i.select ρ) := by
  exact congrArg (d.term.evalIn (ElgotModel.fuel m ops) d.thinΔ) (Thin.selectComp _ _ _)

@[simp] theorem cmd_letBind (p : TProd L A Γ) (d : TCmd L (A :: Γ) Δ) (ρ : Env V Γ) :
    cmd m (letBind p d) ρ = cmd m d (prod p ρ,ρ) := by
  obtain ⟨_,i,_,_,d⟩ := d
  cases i with
  | skip => rfl
  | keep => rw [letBind,cmd_cut]; rfl

@[simp] theorem cmd_perform (op : L.Eff A B) (p : TProd L A Γ) (k : TCons L B Γ Δ)
    (ρ : Env V Γ) :
    cmd m (perform op p k) ρ = Fuel.request (R := State) (X := Val V B) (E := E) (fun s => m (⟨op, prod p ρ⟩,s)) (cons m k ρ) := by
  exact congrArg (fun f => Fuel.request (R := State) (X := Val V B) (E := E) (fun s => m (⟨op,p.term.evalVal V ops f.1⟩,s))
    (k.term.evalIn (ElgotModel.fuel m ops) k.thinΔ f.2)) (Thin.selectCoprod p.thin k.thin ρ)

private theorem run_ext {X : Type} {u v : Fuel.Run State E X}
    (eq : ∀ s n, u s n = v s n) : u = v := by
  obtain ⟨u,_⟩ := u
  obtain ⟨v,_⟩ := v
  have same : u = v := funext fun s => funext (eq s)
  cases same
  rfl

variable {Ω : Ctx}

private theorem skipExit (z : Option (Relational.Out State E (ExitVal V Ω))) :
    z.map (Sum.map id (Prod.map (Thin.skip (x := A) (Thin.id Ω)).injectExit id)) =
      z.map (Sum.map id (Prod.map Sum.inr id)) := by
  rcases z with _|(_|⟨z,t⟩)
  · rfl
  · rfl
  · simp only [Option.map_some, Sum.map_inr, Prod.map_apply, Thin.injectExit, Thin.injectExitId]
    rfl

theorem skipCmd (d : Command L Γ Δ) (i : Thin Δ Ω) (ρ : Env V Γ)
    (s : State) (n : Nat) :
    d.evalIn (ElgotModel.fuel m ops) (.skip (x := A) i) ρ s n =
      (d.evalIn (ElgotModel.fuel m ops) i ρ s n).map (Sum.map id (Prod.map Sum.inr id)) := by
  have eq := Command.fuel_comp m ops d i (.skip (x := A) (.id _)) ρ s n
  change d.evalIn (ElgotModel.fuel m ops) (.skip (x := A) (i.comp (.id _))) ρ s n = _ at eq
  rw [Thin.compId] at eq
  rw [eq]
  exact skipExit _

private theorem skipCons (k : Consumer L A Γ Δ) (i : Thin Δ Ω) (ρ : Env V Γ)
    (x : Val V A) (s : State) (n : Nat) :
    k.evalIn (ElgotModel.fuel m ops) (.skip (x := A) i) ρ x s n =
      (k.evalIn (ElgotModel.fuel m ops) i ρ x s n).map (Sum.map id (Prod.map Sum.inr id)) := by
  have eq := Consumer.fuel_comp m ops k i (.skip (x := A) (.id _)) ρ x s n
  change k.evalIn (ElgotModel.fuel m ops) (.skip (x := A) (i.comp (.id _))) ρ x s n = _ at eq
  rw [Thin.compId] at eq
  rw [eq]
  exact skipExit _

@[simp] theorem cmd_join (d : TCmd L Γ (A :: Δ)) (k : TCons L A Γ Δ) (ρ : Env V Γ) :
    cmd m (join d k) ρ = Fuel.bind (cmd m d ρ) (Sum.elim (cons m k ρ) Fuel.ret) := by
  obtain ⟨_,g,_,i,d⟩ := d
  cases i with
  | keep i =>
    rw [join]
    dsimp only [cmd,Command.evalIn,cons]
    rw [Thin.coprodLeft, Thin.coprodRight, Thin.selectCoprod]
    rfl
  | skip i =>
    apply run_ext
    intro s n
    change d.evalIn (ElgotModel.fuel m ops) i (g.select ρ) s n =
      (d.evalIn (ElgotModel.fuel m ops) (.skip (x := A) i) (g.select ρ) s n).bind
        (fun u => Fuel.resume (Sum.elim (cons m k ρ) Fuel.ret) u n)
    rw [skipCmd]
    cases d.evalIn (ElgotModel.fuel m ops) i (g.select ρ) s n with
    | none => rfl
    | some x => cases x <;> rfl

/-- An actual loop consumes one unit of fuel to enter the body.
If the back-edge is absent, the emitted cut needs no such unit. -/
theorem cmd_loop (p : TProd L A Γ) (k : TCons L A Γ (A :: Δ)) (ρ : Env V Γ)
    (s : State) (n : Nat) :
    ∃ j, cmd m (loop p k) ρ s n =
      Fuel.iterate (cons m k ρ) (prod p ρ) s j := by
  obtain ⟨_,g,_,i,k⟩ := k
  cases i with
  | keep i =>
    refine ⟨n,?_⟩
    rw [loop,cmd_cut]; rfl
  | skip i =>
    refine ⟨n+1,?_⟩
    rw [loop,cmd_cut,Fuel.iterate]
    dsimp only [cons]
    rw [skipCons]
    cases k.evalIn (ElgotModel.fuel m ops) i (g.select ρ) (prod p ρ) s n with
    | none => rfl
    | some x => cases x <;> rfl

@[simp] theorem cmd_branch (b : TProd L Bit Γ) (yes no : TCmd L Γ Δ) (ρ : Env V Γ) :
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

@[simp] theorem cmd_choose (b : Bool × TProd L Bit Γ) (yes no : TCmd L Γ Δ) (ρ : Env V Γ) :
    cmd m (Internal.choose b yes no) ρ = if test b ρ then cmd m yes ρ else cmd m no ρ := by
  rcases b with ⟨_|_,p⟩ <;> dsimp only [Internal.choose, test] <;>
    rw [cmd_branch]
  · exact choose_false (prod p ρ) _ _
  · exact choose_true (prod p ρ) _ _

@[simp] theorem cmd_call (op : L.Eff A B) (p : TProd L A Γ) (d : TCmd L (B :: Γ) Δ)
    (ρ : Env V Γ) :
    cmd m (call op p d) ρ =
      Fuel.request (R := State) (X := Val V B) (E := E) (fun s => m (⟨op,prod p ρ⟩,s)) (fun x => cmd m d (x,ρ)) := by
  rw [call, cmd_perform]
  rw [cons_bind_fn]

@[simp] theorem cmd_returnVal (p : TProd L A Γ) (ρ : Env V Γ) :
    cmd m (returnVal (Δ := Δ) p) ρ = Fuel.ret (.inl (prod p ρ)) := by
  rw [returnVal, cmd_cut, cons_covar]
  rfl

@[simp] theorem cmd_closed (d : TCmd L [] Δ) :
    d.closed.eval (ElgotModel.fuel m ops) ⟨⟩ = cmd m d ⟨⟩ := by
  obtain ⟨_,i,_,_,d⟩ := d
  cases i
  rfl

end SteleBridge.Builder
