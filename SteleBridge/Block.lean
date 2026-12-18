import SteleBridge.Scope
import SteleBridge.Pack
import SteleBridge.ElabShort

/-! # Open blocks and their continuations

A normal exit hands a synchronized scope to the enclosing continuation.
A return or stop bypasses that continuation. The write set is a frame
condition on local names, independent of effects on the account map.
-/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd prod)

noncomputable abbrev Runs := Stele.Frame → EVM.State → Stele.ExecResult → Prop
abbrev S (u : Site) (x : Stele.Stmt) : Runs := fun fr e => Stele.ExecStmt u.cfg fr e x
abbrev Seq (u : Site) (xs : List Stele.Stmt) : Runs := fun fr e => Stele.ExecBlock u.cfg fr e xs
abbrev RTy := Frontend.Stele.Ty
noncomputable abbrev Obs (u : Site) (Δ : Internal.Ctx) := Relational.Out State (Stop u.p) (ExitVal V Δ)

inductive Return : Option RTy → List Stele.Value → Nat × Nat → Prop
  | void : Return none [] (0,0)
  | scalar {ty n x} : Represents ty n x → Return (some ty) [x] (32,n)

/-- A bare return at deployment carries the current immutable frame.
Runtime returns carry the encoded ABI pair. -/
def Delivered : (kind : ResultKind) → Data → List Stele.Value → Val V kind.shape → Prop
  | .abi ty => fun _ vs p => Return ty vs p
  | .publish outs => fun l vs p => vs = [] ∧ Packed outs l p
  | .word ty => fun _ vs n => ∃ x, vs = [x] ∧ Represents ty n x

variable {Δ Γ : Internal.Ctx}

def ReturnShape : Exit Δ → Sonatina.Sequent.Ty Unit
  | .none => .zero
  | .result ty _ => ty.shape

def DeliveredTo : (dest : Exit Δ) → Data → List Stele.Value → Val V (ReturnShape dest) → Prop
  | .none => fun _ _ _ => False
  | .result ty _ => Delivered ty

def sendTo : (dest : Exit Δ) → Val V (ReturnShape dest) → ExitVal V Δ
  | .none, x => x.elim
  | .result _ i, x => ExitVal.inject i x

inductive Post (u : Site) (l : Data) (writes : List String)
    (exit : Exit Δ) (k : Tail Δ) (fuel : Nat) :
    Control Δ → Stele.ExecResult → Obs u Δ → Prop
  | normal {ctrl} {Γ₁ : Internal.Ctx} {l' e' t' out} {s : Locals Γ₁} {ρ : Env V Γ₁} {d}
      (align : Aligned u l' e' t') (rest : Rest writes l l')
      (sync : Sync s ρ l')
      (compiled : k s = .ok d)
      (run : cmd (machineFor u.p) d ρ t' fuel = some out) :
      Post u l writes exit k fuel ctrl (.ok (u.fr l') e') out
  | returned {ctrl} {l' e' t' vs p} (align : Aligned u l' e' t') (rep : DeliveredTo exit l' vs p) :
      Post u l writes exit k fuel ctrl (.returned (u.fr l') e' (some vs)) (.inr (sendTo exit p,t'))
  | reverted {ctrl} : Post u l writes exit k fuel ctrl .reverted (.inl (revert u.p))
  | forbidden {ctrl} (hp : u.p = false) :
      Post u l writes exit k fuel ctrl .staticViolation (.inl (violation u.p))

  | broke {b c : LoopExit Δ} {l' e' t' v} (align : Aligned u l' e' t')
      (rest : Rest writes l l') (packed : Packed b.vars l' v) :
      Post u l writes exit k fuel (.inside b c) (.break (u.fr l') e') (.inr (ExitVal.inject b.label v,t'))
  | continued {b c : LoopExit Δ} {l' e' t' v} (align : Aligned u l' e' t')
      (rest : Rest writes l l') (packed : Packed c.vars l' v) :
      Post u l writes exit k fuel (.inside b c) (.continue (u.fr l') e') (.inr (ExitVal.inject c.label v,t'))

noncomputable abbrev Assume := Data → EVM.State → Prop

def Correct (u : Site) (b : Block) (src : Runs)
    (pre : Assume := fun _ _ => True) : Prop :=
  ∀ {l e t}, Aligned u l e t → pre l e → ∀ {Γ Δ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ},
    Sync s ρ l → ∀ (exit : Exit Δ) (ctrl : Control Δ) (k : Tail Δ) {d fuel out},
    b.run s exit ctrl k = .ok d →
    cmd (machineFor u.p) d ρ t fuel = some out →
    ∃ result, src (u.fr l) e result ∧ Post u l b.changes exit k fuel ctrl result out

variable {u : Site} {a b : Block} {x : Stele.Stmt} {xs : List Stele.Stmt}

variable {pre post : Assume}

theorem Correct.restrict (p : Correct u a (S u x)) : Correct u a (S u x) pre :=
  fun h _ => p h True.intro

theorem emptyBlock : Correct u (stmts u.slots []) (Seq u []) pre := by
  intro l e t align _ _ _ _ _ sync exit ctrl k d fuel out hc run
  exact ⟨_,.nil,.normal align (fun _ _ => rfl) sync hc run⟩

def NextFacts (u : Site) (a : Block) (x : Stele.Stmt) (pre post : Assume) : Prop :=
  ∀ {l e t l' e' t'}, Aligned u l e t → pre l e → S u x (u.fr l) e (.ok (u.fr l') e') →
    Aligned u l' e' t' → Rest a.changes l l' → post l' e'

/-- Compose the local frame condition across consecutive commands,
including non-local jumps out of the second command. -/
theorem Post.prepend {l l' w w' exit k fuel ctrl r z} (rest : Rest w l l')
    (h : Post (Δ := Δ) u l' w' exit k fuel ctrl r z) :
    Post u l (w ++ w') exit k fuel ctrl r z := by
  have combine {l''} (h : Rest w' l' l'') : Rest (w ++ w') l l'' :=
    fun n hn => (h n (fun j => hn (List.mem_append_right _ j))).trans
      (rest n (fun j => hn (List.mem_append_left _ j)))
  cases h with
  | reverted => exact .reverted
  | forbidden p => exact .forbidden p
  | returned a v => exact .returned a v
  | normal a' rest' sy c r => exact .normal a' (combine rest') sy c r
  | broke a rest' h => exact .broke a (combine rest') h
  | continued a rest' h => exact .continued a (combine rest') h

theorem sequence_ok (first : Correct u a (S u x) pre)
    (more : Correct u b (Seq u xs) post) (update : NextFacts u a x pre post) :
    Correct u (sequence a b) (Seq u (x :: xs)) pre := by
  intro l e t align valid _ _ _ _ sync exit ctrl k d fuel out hc run
  obtain ⟨r,ex,h⟩ := first align valid sync exit ctrl
    (fun s => b.run s exit ctrl k) hc run
  cases h with
  | reverted => exact ⟨_,.consRevert ex,.reverted⟩
  | forbidden p => exact ⟨_,.consStatic ex,.forbidden p⟩
  | returned a v => exact ⟨_,.consReturn ex,.returned a v⟩
  | broke a rest h => exact ⟨_,.consBreak ex,.broke a
      (fun n hn => rest n (fun j => hn (List.mem_append_left _ j))) h⟩
  | continued a rest h => exact ⟨_,.consContinue ex,.continued a
      (fun n hn => rest n (fun j => hn (List.mem_append_left _ j))) h⟩
  | normal align' rest sync' c' run' =>
    obtain ⟨r,ex',h⟩ := more align' (update align valid ex align' rest) sync' exit ctrl k c' run'
    exact ⟨r,.consNormal ex ex',h.prepend rest⟩

abbrev Reads (u : Site) (f : Eval) (a : Stele.Expr) (pre : Assume := fun _ _ => True) :=
  ∀ {l e t} (h : Aligned u l e t), pre l e → Sim h.ctx f a

variable {f : Eval} {expr : Stele.Expr}

theorem require_ok (read : Reads u f expr pre) :
    Correct u ⟨[],fun s _ _ k => asCond f s fun i guard => do
      return Internal.choose guard (← k (Internal.shift i s)) Internal.fail,[]⟩ (S u (.require expr)) pre := by
  intro l e t align valid Γ Δ s ρ sync exit ctrl k d fuel out hc run
  rcases asCond_ok (read align valid) sync (k := fun j g => do
    return Internal.choose g (← k (Internal.shift j s)) Internal.fail) hc run with
    ⟨h,rfl⟩ | ⟨Γ₁,j,g,t',ρ',ht,sel,eq,path⟩
  · exact ⟨_,.requireRevert h,.reverted⟩
  cases tail : k (Internal.shift j s) <;> rw [tail] at ht <;> cases ht
  rw [Builder.cmd_choose,test_eq] at path
  split at path
  next yes =>
    rw [yes] at eq
    exact ⟨_,.requireTrue eq,.normal align (fun _ _ => rfl) (sync.shift j sel) tail path⟩
  next no =>
    rw [Bool.eq_false_iff.mpr no] at eq
    rw [fail_run] at path
    cases path
    exact ⟨_,.requireFalse eq,.reverted⟩

end SteleBridge.Elab
