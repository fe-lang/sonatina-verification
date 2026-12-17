import Sonatina.Sequent.Verify
import Sonatina.Sequent.Fuel

/-! # Calls to verified sequent bodies

A table extends a language with one typed request per index. The body belongs
to the underlying language, which can itself include earlier tables. Each
request computes its result from a total verification derivation. -/

set_option autoImplicit false
set_option genInjectivity false

universe s p e v r err b i w z q p'

namespace Sonatina.Sequent
open Prelude Prelude.Container Relational

inductive CallOp {Base : Type s} {Id : Type i} (types : Id → Ty Base × Ty Base) :
    Ty Base → Ty Base → Type i where
  | call (f : Id) : CallOp types (types f).1 (types f).2

abbrev CallOp.sig {Base : Type s} {Id : Type i} (types : Id → Ty Base × Ty Base) : Sig :=
  ⟨Base, fun _ _ => Empty, CallOp types⟩

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {R : Type r} {E : Type err}
  {Id : Type i} {m : Machine (Eff L V) R E}

/-- All finite runs of the same command from the same state agree, since
the executable interpreter can always increase two budgets to a common one. -/
theorem Command.relDet {D Γ : Ctx L.Base} {ops : PureOp L V} {ρ : Env V Γ} {s : R}
    {x y : Out R E (ExitVal V D)} (d : Command L D Γ)
    (a : d.eval (ElgotModel.rel m ops) ρ s x)
    (b : d.eval (ElgotModel.rel m ops) ρ s y) : x = y := by
  obtain ⟨i, ha⟩ := (d.relIffFuel m ops ρ s x).mp ⟨a⟩
  obtain ⟨j, hb⟩ := (d.relIffFuel m ops ρ s y).mp ⟨b⟩
  let run : Fuel.Run R E (ExitVal V D) := d.eval (ElgotModel.fuel m ops) ρ
  exact Option.some.inj ((run.stable (Nat.le_add_right i j) ha).symm.trans
    (run.stable (Nat.le_add_left j i) hb))

/-- A single return label contributes only its payload. Stops pass through. -/
def CallTable.reply {X : Type v} : Out R E (X ⊕ PEmpty.{v+1}) → Out R E X
  | .inl e => .inl e
  | .inr (z,t) => .inr (Sum.elim id PEmpty.elim z,t)

def CallTable.exit {X : Type v} : Out R E X → Out R E (X ⊕ PEmpty.{v+1})
  | .inl e => .inl e
  | .inr (x,t) => .inr (.inl x,t)

/-- A total table covers every input and runtime, including faulting inputs.
The dependent postcondition can distinguish faults from clean stops. -/
structure CallTable (types : Id → Ty L.Base × Ty L.Base) (ops : PureOp L V)
    (r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)) where
  body : (f : Id) → Command L [(types f).2] [(types f).1]
  post : (f : Id) → Val V (types f).1 → R → Out R E (Val V (types f).2) → Type q
  verify : ∀ f x s, Command.Verify (@ops) r true (D := [(types f).2]) (fun out => post f x s (CallTable.reply out))
    (body f) (x,⟨⟩) s

namespace CallTable

variable {P : Ty L.Base → Ty L.Base → Type p'} {types : Id → Ty L.Base × Ty L.Base} {ops : PureOp L V}
  {r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)}
  (T : CallTable (L := L) types (@ops) r) (ev : Evidence r m)

def machine : Machine (Eff ⟨L.Base,P,CallOp types⟩ V) R E
  | (⟨.call f,x⟩,s) => reply ((T.verify f x s).total ev).1

def spec : DepPoly.{_,_,w,_} ((Eff ⟨L.Base,P,CallOp types⟩ V).runtime R E) where
  Pre _ := PUnit
  Post
    | (⟨.call f,x⟩,s), _ => T.post f x s

def evidence : Evidence (T.spec (P := P)) (T.machine (P := P) ev)
  | (⟨.call f,x⟩,s), _ => ((T.verify f x s).total ev).2.2

theorem exit_reply {X : Type v} (y : Out R E (X ⊕ PEmpty.{v+1})) : exit (reply y) = y := by
  rcases y with _ | ⟨_ | x, _⟩
  · rfl
  · rfl
  · exact PEmpty.elim x

theorem reply_exit {X : Type v} (y : Out R E X) : reply (exit y) = y := by
  cases y <;> rfl

def path (f : Id) (x : Val V (types f).1) (s : R) :
    (T.body f).eval (ElgotModel.rel m ops) (x,⟨⟩) s (exit (T.machine (P := P) ev (⟨.call f,x⟩,s))) := by
  rw [machine, exit_reply]
  exact ((T.verify f x s).total ev).2.1

/-- The underlying frame rule only asks for preservation of clean stops.
Classifying stopped replies supplies the corresponding disjunction in LocalAt. -/
def localMachine [PRSA R] {Bad : E → Type b} (loc : m.Local Bad)
    (classify : ∀ e, Bad e ⊕ PLift (Bad e → False)) : (T.machine (P := P) ev).Local Bad := by
  rintro sent frame whole σ ⟨op,x⟩
  cases op with
  | call f =>
    let d := T.body f
    have small := T.path (P := P) ev f x sent
    have big := T.path (P := P) ev f x whole
    have lift := d.localEval loc ops (x,⟨⟩) σ small
    cases hs : T.machine (P := P) ev (⟨.call f,x⟩,sent) with
    | inl e =>
      rw [hs] at lift
      cases classify e with
      | inl bad => exact .inl bad
      | inr clean =>
        refine .inr ⟨⟨?_⟩⟩
        have eq := d.relDet big (lift clean.down)
        exact (reply_exit _).symm.trans (congrArg reply eq)
    | inr z =>
      rw [hs] at lift
      obtain ⟨y,sep,p⟩ := lift
      refine ⟨⟨y,sep,?_⟩⟩
      have eq := d.relDet big p
      exact (reply_exit _).symm.trans (congrArg reply eq)

end CallTable
end Sonatina.Sequent
