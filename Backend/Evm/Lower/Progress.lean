import Backend.Evm.Lower.Block

/-!
# Finite fuel and confined prefixes

Source fuel counts nested loop entries. The first visit can be free when
a body has no edge to its head, but every *re-entry* executes a JUMPDEST.
Charging one initial visit per enclosing loop suffices for all budgets.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {n i j k g h : Nat}
  {allowed more : Access → Prop} {m t : Machine}

mutual
  def loopDepth : {D Γ : Ctx L.Base} → Command L D Γ → Nat
    | _, _, .cut _ _ k => bodyDepth k
    | _, _, .perform _ _ _ k => bodyDepth k
    | _, _, .join d _ k => maxNat (loopDepth d) (bodyDepth k)
    | _, _, .loop _ _ k => bodyDepth k + 1

  def bodyDepth : {A : Ty L.Base} → {D Γ : Ctx L.Base} → Consumer L A D Γ → Nat
    | _, _, _, .covar _ => 0
    | _, _, _, .absurd => 0
    | _, _, _, .muTilde d => loopDepth d
    | _, _, _, .drop d => loopDepth d
    | _, _, _, .split _ d => loopDepth d
    | _, _, _, .caseSum l _ r => maxNat (bodyDepth l) (bodyDepth r)
end

/-- The prefix need not end on a block boundary. This counts machine
charges, including the conservative prices of storage instructions. -/
def Spends (cd : CallData) (code : List Opcode) (allowed : Access → Prop)
    (m : Machine) (k : Nat) : Prop :=
  ∃ g t, k ≤ g ∧ Machine.ReachesIn cd code allowed m g t

theorem Spends.before (run : Machine.ReachesIn cd code allowed m g t)
    (last : Spends cd code allowed t k) : Spends cd code allowed m k := by
  obtain ⟨a,x,le,path⟩ := last
  exact ⟨g+a,x,Nat.le_trans le (Nat.le_add_left _ _),run.trans path⟩

theorem Spends.mono (run : Spends cd code allowed m k)
    (incl : ∀ a, allowed a → more a) : Spends cd code more m k := by
  obtain ⟨a,x,le,path⟩ := run
  exact ⟨a,x,le,path.mono incl⟩

/-- A static frame stops before the first store or event instruction.
In particular the prefix is confined to the preceding access policy. -/
def AtForbidden (cd : CallData) (code : List Opcode) (allowed : Access → Prop)
    (m : Machine) : Prop :=
  ∃ g t y, Machine.ReachesIn cd code allowed m g t ∧ t.step cd code = some (.next y) ∧
    ((∃ key, t.access code = some (.sstore key)) ∨ t.access code = some .log ∨
      (∃ key, t.access code = some (.tstore key)) ∨
      ∃ v, t.access code = some (.external v) ∧ v ≠ 0)

theorem AtForbidden.before (run : Machine.ReachesIn cd code allowed m g t)
    (last : AtForbidden cd code allowed t) : AtForbidden cd code allowed m := by
  obtain ⟨a,x,y,path,hit⟩ := last
  exact ⟨g+a,x,y,run.trans path,hit⟩

theorem AtForbidden.mono (run : AtForbidden cd code allowed m)
    (incl : ∀ a, allowed a → more a) : AtForbidden cd code more m := by
  obtain ⟨a,x,y,path,hit⟩ := run
  exact ⟨a,x,y,path.mono incl,hit⟩

theorem timeout_mono {X : Type} {f : Fuel.Run R E X} {s : R}
    (le : i ≤ j) (timeout : f s (k + j) = none) : f s (k + i) = none := by
  cases e : f s (k + i) with
  | none => rfl
  | some _ => cases timeout.symm.trans (f.stable (Nat.add_le_add_left le k) e)

theorem bodyPath (machine : Container.Machine (Eff L V) R E) (ops : PureOp L V)
    (b : Consumer L A D Γ) (ρ : Env V Γ) (x : Val V A) {s : R} {out}
    (ok : b.eval (ElgotModel.fuel machine ops) ρ x s n = some out) :
    Nonempty (b.eval (ElgotModel.rel machine ops) ρ x s out) := by
  let d := Command.cut (L := L) (.var (A := A)) (.left (Cover.allRight Γ)) b
  have sim := d.relIffFuel machine ops (x,ρ) s out
  dsimp only [d, Command.eval, Sep.split] at sim
  rw [Cover.splitAllRight] at sim
  exact sim.mpr ⟨n,ok⟩

/-- Loop induction is uniform across stack and memory-resident captures.
Only the back-edge must spend gas, including when nested loops time out. -/
theorem progressIter {A B : Type} {f : A → Fuel.Run R E (A ⊕ B)}
    {Inv : A → R → World → Prop} {entry : A → World → Machine}
    {a : A} {s : R} {w : World}
    (init : Inv a s w)
    (body : ∀ a s w, Inv a s w → ∀ k, f a s (k + n) = none →
      Spends cd code (rt.Allowed s) (entry a w) k)
    (back : ∀ a s w, Inv a s w → ∀ b t i, f a s i = some (.inr (.inl b,t)) →
      ∃ u g, Inv b t u ∧ 0 < g ∧ Machine.ReachesIn cd code (rt.Allowed s) (entry a w) g (entry b u) ∧
        (∀ q, rt.Allowed t q → rt.Allowed s q))
    (timeout : Fuel.iterate f a s (k + (n + 1)) = none) :
    Spends cd code (rt.Allowed s) (entry a w) k := by
  induction k generalizing a s w with
  | zero => exact ⟨0,_,Nat.le_refl _,.refl _⟩
  | succ k ih =>
    rw [Nat.add_succ,Fuel.iterate] at timeout
    cases mid : f a s (k + 1 + n) with
    | none => exact body a s w init _ mid
    | some out =>
      rw [mid] at timeout
      rcases out with e | ⟨b | z,t⟩
      · contradiction
      · obtain ⟨u,g,valid,pos,path,incl⟩ := back a s w init b t _ mid
        rw [Nat.succ_add,← Nat.add_succ] at timeout
        obtain ⟨r,x,le,run⟩ := ih valid timeout
        exact ⟨g+r,x,Nat.le_trans (Nat.le_of_eq (Nat.add_comm k 1)) (Nat.add_le_add pos le),
          path.trans (run.mono incl)⟩
      · contradiction

end Sonatina.Typed.Lower
