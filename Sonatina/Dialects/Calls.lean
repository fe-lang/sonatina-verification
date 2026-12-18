import Sonatina.Sequent.Verify
import Sonatina.Sequent.Fuel

/-! # Calls to verified sequent bodies

A table extends a language with one typed request per index. The body belongs
to the underlying language, which can itself include earlier tables. A precondition grants a
client the callee’s postcondition. Its operational meaning is independent
of that grant, including faults on inputs outside the specification. -/

set_option autoImplicit false
universe s p e v r err b i w z q w'

namespace Sonatina.Sequent
open Prelude Prelude.Container Relational Sonatina.Binding

inductive CallOp {Base : Type s} {Id : Type i} (types : Id → Ty Base × Ty Base) :
    Ty Base → Ty Base → Type i where
  | call (f : Id) : CallOp types (types f).1 (types f).2

abbrev CallOp.sig {Base : Type s} {Id : Type i} (types : Id → Ty Base × Ty Base) : Sig :=
  ⟨Base, fun _ _ => Empty, CallOp types⟩

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {R : Type r} {E : Type err}
  {Id : Type i} {m : Machine (Eff L.Base L.Eff V) R E}

/-- All finite runs of the same command from the same state agree, since
the executable interpreter can always increase two budgets to a common one. -/
theorem Command.relDetIn {Γ Δ Ω : Ctx L.Base} {ops : PureOp L V} {ρ : Env V Γ} {s : R}
    {x y : Out R E (ExitVal V Ω)} (d : Command L Γ Δ) (ι : Thin Δ Ω)
    (a : d.evalIn (ElgotModel.rel m ops) ι ρ s x)
    (b : d.evalIn (ElgotModel.rel m ops) ι ρ s y) : x = y := by
  obtain ⟨i, ha⟩ := (d.relIffFuelIn m ops ι ρ s x).mp ⟨a⟩
  obtain ⟨j, hb⟩ := (d.relIffFuelIn m ops ι ρ s y).mp ⟨b⟩
  let run : Fuel.Run R E (ExitVal V Ω) := d.evalIn (ElgotModel.fuel m ops) ι ρ
  exact Option.some.inj ((run.stable (Nat.le_add_right i j) ha).symm.trans
    (run.stable (Nat.le_add_left j i) hb))

theorem Command.relDet {Δ Γ : Ctx L.Base} {ops : PureOp L V} {ρ : Env V Γ} {s : R}
    {x y : Out R E (ExitVal V Δ)} (d : Command L Γ Δ)
    (a : d.eval (ElgotModel.rel m ops) ρ s x)
    (b : d.eval (ElgotModel.rel m ops) ρ s y) : x = y :=
  d.relDetIn (.id _) a b

/-- A single return label contributes only its payload. Stops pass through. -/
def CallTable.reply {X : Type v} : Out R E (X ⊕ PEmpty.{v+1}) → Out R E X
  | .inl e => .inl e
  | .inr (z,t) => .inr (Sum.elim id PEmpty.elim z,t)

def CallTable.exit {X : Type v} : Out R E X → Out R E (X ⊕ PEmpty.{v+1})
  | .inl e => .inl e
  | .inr (x,t) => .inr (.inl x,t)

/-- The two embeddings select the callee input and reinsert the single
return label, independently. Verification is required on admitted states. -/
structure CallTable (types : Id → Ty L.Base × Ty L.Base) (ops : PureOp L V)
    (r : DepPoly.{_,_,w,z} ((Eff L.Base L.Eff V).runtime R E)) where
  body : (f : Id) → BiThinned (Command L) [(types f).1] [(types f).2]
  pre : (f : Id) → Val V (types f).1 → R → Type w'
  post : (f : Id) → (x : Val V (types f).1) → (s : R) → pre f x s →
    Out R E (Val V (types f).2) → Type q
  verify : ∀ f x s h, Command.VerifyIn (@ops) r true (body f).thinΔ
    (fun out => post f x s h (CallTable.reply out))
    (body f).term ((body f).thinΓ.select (x,⟨⟩)) s

namespace CallTable

variable {types : Id → Ty L.Base × Ty L.Base} {ops : PureOp L V}
  {r : DepPoly.{_,_,w,z} ((Eff L.Base L.Eff V).runtime R E)}
  (T : CallTable.{s,p,e,v,r,err,i,w,z,q,w'} (L := L) types (@ops) r) (ev : Evidence r m)

def spec : DepPoly.{_,_,w',q} ((Eff L.Base (CallOp types) V).runtime R E) where
  Pre
    | (⟨.call f,x⟩,s) => T.pre f x s
  Post
    | (⟨.call f,x⟩,s) => T.post f x s

theorem exit_reply {X : Type v} (y : Out R E (X ⊕ PEmpty.{v+1})) : exit (reply y) = y := by
  rcases y with _ | ⟨_ | x, _⟩
  · rfl
  · rfl
  · exact PEmpty.elim x

theorem reply_exit {X : Type v} (y : Out R E X) : reply (exit y) = y := by
  cases y <;> rfl

/-- A calling convention always presents one argument. The syntax chooses
whether to bind it or discard it, independently of the return support. -/
def bindArg {A : Ty L.Base} {Γ Δ : Ctx L.Base} :
    Thin Γ [A] → Command L Γ Δ → Consumer L A [] Δ
  | .keep .nil, d => .muTilde d
  | .skip .nil, d => .drop d

def enter {A : Ty L.Base} {Γ Δ Ω : Ctx L.Base} {x : Val V A} {s : R}
    {j : Thin Δ Ω} {Q : Out R E (ExitVal V Ω) → Type q} {d : Command L Γ Δ}
    (t : Thin Γ [A]) (v : Command.VerifyIn ops r true j Q d (t.select (x,⟨⟩)) s) :
    Consumer.VerifyIn ops r true j Q (bindArg t d) ⟨⟩ x s := by
  cases t with
  | keep h => cases h; exact .muTilde v
  | skip h => cases h; exact .drop v

def enterPath {A : Ty L.Base} {Γ Δ Ω : Ctx L.Base} {x : Val V A} {s : R}
    {j : Thin Δ Ω} {d : Command L Γ Δ} {y : Out R E (ExitVal V Ω)}
    (t : Thin Γ [A]) (path : d.evalIn (ElgotModel.rel m ops) j (t.select (x,⟨⟩)) s y) :
    (bindArg t d).evalIn (ElgotModel.rel m ops) j ⟨⟩ x s y := by
  cases t with
  | keep h | skip h => cases h; exact path

abbrev Handler {S : Type s} (types : Id → Ty S × Ty S) (V : S → Type v) (R : Type r) (E : Type err) :=
  Machine (Eff S (CallOp types) V) R E

abbrev Path (m : Machine (Eff L.Base L.Eff V) R E) (run : Handler types V R E)
    (f : Id) (x : Val V (types f).1) (s : R) :=
  (T.body f).term.evalIn (ElgotModel.rel m ops) (T.body f).thinΔ
    ((T.body f).thinΓ.select (x,⟨⟩)) s (exit (run (⟨.call f,x⟩,s)))

/-- A machine need agree with the body only where its contract can be used. -/
def evidence (run : Handler types V R E)
    (agree : ∀ f x s, T.pre f x s → T.Path m run f x s) :
    Evidence T.spec run := by
  rintro ⟨⟨op,x⟩,s⟩ h
  cases op with
  | call f =>
    obtain ⟨out,trace,receipt⟩ := (T.verify f x s h).total ev
    have eq := (T.body f).term.relDetIn (T.body f).thinΔ trace (agree f x s h)
    rw [eq,reply_exit] at receipt
    exact receipt

abbrev Finite := ∀ f, (T.body f).term.isAcyclic
abbrev AdmitsAll := ∀ f x s, T.pre f x s

/-- The operational interpretation evaluates the finite request tree even
on a missing cell. No admission witness is inspected. -/
def acyclicMachine (m : Machine (Eff L.Base L.Eff V) R E) (ha : T.Finite) :
    Handler types V R E
  | (⟨.call f,x⟩,s) =>
    reply (m.run ((T.body f).term.evalFreeIn V ops (T.body f).thinΔ (ha f)
      ((T.body f).thinΓ.select (x,⟨⟩))) s)

def totalMachine (all : T.AdmitsAll) : Handler types V R E
  | (⟨.call f,x⟩,s) => reply ((T.verify f x s (all f x s)).total ev).1

/-- A linked provider has an execution on every input. This stronger
interface supports locality, including rejoining arbitrary retained heaps. -/
structure Provider (m : Machine (Eff L.Base L.Eff V) R E) where
  machine : Handler types V R E
  path : ∀ f x s, T.Path m machine f x s

def acyclic (m : Machine (Eff L.Base L.Eff V) R E) (ha : T.Finite) : T.Provider m where
  machine := T.acyclicMachine m ha
  path := by
    intro f x s
    unfold Path
    rw [acyclicMachine, exit_reply]
    exact (T.body f).term.freePathIn m ops _ (ha f) _ _

def total (all : T.AdmitsAll) : T.Provider m where
  machine := T.totalMachine ev all
  path := by
    intro f x s
    unfold Path
    rw [totalMachine, exit_reply]
    exact ((T.verify f x s (all f x s)).total ev).2.1

variable {T}
def Provider.evidence (run : T.Provider m) (ev : Evidence r m) : Evidence T.spec run.machine :=
  T.evidence ev run.machine fun f x s _ => run.path f x s

/-- The underlying frame rule only asks for preservation of clean stops.
Classifying stopped replies supplies the corresponding disjunction in LocalAt. -/
def Provider.localMachine (run : T.Provider m) [PRSA R] {Bad : E → Type b} (loc : m.Local Bad)
    (classify : ∀ e, Bad e ⊕ PLift (Bad e → False)) : run.machine.Local Bad := by
  rintro sent frame whole σ ⟨op,x⟩
  cases op with
  | call f =>
    let d := (T.body f).term
    have small := run.path f x sent
    have big := run.path f x whole
    have lift := d.localEvalIn loc ops (T.body f).thinΔ ((T.body f).thinΓ.select (x,⟨⟩)) σ small
    cases hs : run.machine (⟨.call f,x⟩,sent) with
    | inl e =>
      rw [hs] at lift
      cases classify e with
      | inl bad => exact .inl bad
      | inr clean =>
        refine .inr ⟨⟨?_⟩⟩
        have eq := d.relDetIn (T.body f).thinΔ big (lift clean.down)
        exact (reply_exit _).symm.trans (congrArg reply eq)
    | inr z =>
      rw [hs] at lift
      obtain ⟨y,sep,p⟩ := lift
      refine ⟨⟨y,sep,?_⟩⟩
      have eq := d.relDetIn (T.body f).thinΔ big p
      exact (reply_exit _).symm.trans (congrArg reply eq)

variable (T)
def acyclicLocal [PRSA R] {Bad : E → Type b} (loc : m.Local Bad)
    (classify : ∀ e, Bad e ⊕ PLift (Bad e → False)) (ha : T.Finite) :
    (T.acyclicMachine m ha).Local Bad :=
  (T.acyclic m ha).localMachine loc classify

end CallTable
end Sonatina.Sequent
