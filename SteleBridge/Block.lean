import SteleBridge.Scope
import SteleBridge.ElabShort

/-! # Open blocks and their continuations

A normal exit hands a synchronized scope to the enclosing continuation.
A return or stop bypasses that continuation. The write set is a frame
condition on local names, independent of effects on the account map.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd prod)

noncomputable abbrev Runs := Stele.Frame → EVM.State → Stele.ExecResult → Prop
abbrev S (u : Site) (x : Stele.Stmt) : Runs := fun fr e => Stele.ExecStmt u.cfg fr e x
abbrev Seq (u : Site) (xs : List Stele.Stmt) : Runs := fun fr e => Stele.ExecBlock u.cfg fr e xs
abbrev RTy := Frontend.Stele.Ty
noncomputable abbrev Obs (u : Site) (D : Internal.Ctx) := Relational.Out State (Stop u.p) (ExitVal V D)
def Rest (writes : List String) (l l' : Stele.Store) := ∀ n, n ∉ writes → l'.get? n = l.get? n

inductive Return : Option RTy → List Stele.Value → Nat × Nat → Prop
  | void : Return none [] (0,0)
  | scalar {ty n x} : Represents ty n x → Return (some ty) [x] (32,n)

variable {D Γ : Internal.Ctx}

inductive Post (u : Site) (l : Stele.Store) (writes : List String)
    (ty : Option RTy) (i : Elem Pair D) (k : Tail D) (fuel : Nat) :
    Stele.ExecResult → Obs u D → Prop
  | normal {Δ : Internal.Ctx} {l' e' t' out} {s : Locals Δ} {ρ : Env V Δ} {d}
      (align : Aligned u l' e' t') (rest : Rest writes l l')
      (sync : Sync s ρ l') (names : Names s)
      (compiled : k s = .ok d)
      (run : cmd (machineFor u.p) d ρ t' fuel = some out) :
      Post u l writes ty i k fuel (.ok (u.fr l') e') out
  | returned {l' e' t' vs p} (align : Aligned u l' e' t') (rep : Return ty vs p) :
      Post u l writes ty i k fuel (.returned (u.fr l') e' (some vs)) (.inr (ExitVal.inject i p,t'))
  | reverted : Post u l writes ty i k fuel .reverted (.inl (revert u.p))
  | forbidden (hp : u.p = false) :
      Post u l writes ty i k fuel .staticViolation (.inl (violation u.p))

noncomputable abbrev Assume := Stele.Store → EVM.State → Prop

def Correct (u : Site) (b : Block) (src : Runs)
    (pre : Assume := fun _ _ => True) : Prop :=
  ∀ {l e t}, Aligned u l e t → pre l e → ∀ {Γ D : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ},
    Sync s ρ l → Names s → ∀ (ty : Option RTy) (i : Elem Pair D) (k : Tail D) {d fuel out},
    b.run s (.envelope ty i) k = .ok d →
    cmd (machineFor u.p) d ρ t fuel = some out →
    ∃ result, src (u.fr l) e result ∧ Post u l b.writes ty i k fuel result out

variable {u : Site} {a b : Block} {x : Stele.Stmt} {xs : List Stele.Stmt}

variable {pre post : Assume}

theorem Correct.restrict (p : Correct u a (S u x)) : Correct u a (S u x) pre :=
  fun h _ => p h True.intro

theorem emptyBlock : Correct u (stmts u.slots []) (Seq u []) pre := by
  intro l e t align _ _ _ _ _ sync names ty i k d fuel out hc run
  exact ⟨_,.nil,.normal align (fun _ _ => rfl) sync names hc run⟩

def NextFacts (u : Site) (a : Block) (x : Stele.Stmt) (pre post : Assume) : Prop :=
  ∀ {l e t l' e' t'}, Aligned u l e t → pre l e → S u x (u.fr l) e (.ok (u.fr l') e') →
    Aligned u l' e' t' → Rest a.writes l l' → post l' e'

theorem sequence_ok (first : Correct u a (S u x) pre)
    (more : Correct u b (Seq u xs) post) (update : NextFacts u a x pre post) :
    Correct u (sequence a b) (Seq u (x :: xs)) pre := by
  intro l e t align valid _ _ _ _ sync names ty i k d fuel out hc run
  obtain ⟨r,ex,h⟩ := first align valid sync names ty i
    (fun s => b.run s (.envelope ty i) k) hc run
  cases h with
  | reverted => exact ⟨_,.consRevert ex,.reverted⟩
  | forbidden p => exact ⟨_,.consStatic ex,.forbidden p⟩
  | returned a v => exact ⟨_,.consReturn ex,.returned a v⟩
  | normal align' rest sync' names' c' run' =>
    obtain ⟨r,ex',h⟩ := more align' (update align valid ex align' rest) sync' names' ty i k c' run'
    refine ⟨r,.consNormal ex ex',?_⟩
    cases h with
    | reverted => exact .reverted
    | forbidden p => exact .forbidden p
    | returned a v => exact .returned a v
    | normal a' rest' sy ns c r =>
      exact .normal a' (fun n hn =>
        (rest' n (fun h => hn (List.mem_append_right _ h))).trans
          (rest n (fun h => hn (List.mem_append_left _ h)))) sy ns c r

abbrev Reads (u : Site) (f : Eval) (a : Stele.Expr) (pre : Assume := fun _ _ => True) :=
  ∀ {l e t} (h : Aligned u l e t), pre l e → Sim h.ctx f a

variable {f : Eval} {expr : Stele.Expr}

theorem require_ok (read : Reads u f expr pre) :
    Correct u ⟨[],fun s _ k => asCond f s fun i guard => do
      return Internal.choose guard (← k (Internal.shift i s)) Internal.fail,false⟩ (S u (.require expr)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k d fuel out hc run
  rcases asCond_ok (read align valid) sync (k := fun j g => do
    return Internal.choose g (← k (Internal.shift j s)) Internal.fail) hc run with
    ⟨h,rfl⟩ | ⟨Δ,j,g,t',ρ',ht,sel,eq,path⟩
  · exact ⟨_,.requireRevert h,.reverted⟩
  cases tail : k (Internal.shift j s) <;> rw [tail] at ht <;> cases ht
  rw [Builder.cmd_choose,test_eq] at path
  split at path
  next yes =>
    rw [yes] at eq
    exact ⟨_,.requireTrue eq,.normal align (fun _ _ => rfl) (sync.shift j sel) (names.shift j) tail path⟩
  next no =>
    rw [Bool.eq_false_iff.mpr no] at eq
    rw [fail_run] at path
    cases path
    exact ⟨_,.requireFalse eq,.reverted⟩

end SteleBridge.Elab
