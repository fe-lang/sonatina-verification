import Backend.Evm.Lower.Progress

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

/-- Each label records stack-resident captures and immutable spill slots.
Bypassing a frame releases only its stack words. -/
inductive Exits {S : Type u} : Nat → Ctx S → Type u where
  | last {A} : ReturnCode A → Exits 0 [A]
  | subroutine {A} (n : Nat) : Exits (n+1) [A]
  | frame {A D n} (Δ : Ctx S) {Γ : Ctx S} (saved : Slots Γ) :
      Exits n D → Exits (height n Δ) (A :: D)

/-- Pin captures on the stack, without any memory commitments. -/
def Exits.push {S : Type u} {A : Ty S} {D : Ctx S} {h : Nat} (Δ : Ctx S)
    (ex : Exits h D) : Exits (height h Δ) (A :: D) :=
  .frame Δ (Γ := []) ⟨⟩ ex

/-- Memory captures survive resumption without affecting jump heights. -/
def Exits.pin {S : Type u} {A : Ty S} {D Γ : Ctx S} {h : Nat} (pl : Slots Γ)
    (ex : Exits h D) : Exits h (A :: D) :=
  .frame [] pl ex

def Exits.exit {S : Type u} : {n : Nat} → {D : Ctx S} →
    Exits n D → List Nat → Targets → ExitVal V D → Result
  | _, _, .last rc, _, _, z => .ret (rc.encode (ExitVal.get z))
  | _, _, .subroutine (A := A) _, F, _, z =>
    .resume (F.headD 0) (enc A (ExitVal.get z) ++ F.tail)
  | _, A :: _, .frame Δ _ rest, F, t, z =>
    Sum.elim (fun a => .jump (t 0).2 (enc A a ++ F))
      (rest.exit (F.drop (ctxWidth Δ)) (fun n => t (n+1))) z

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D X Y Z : Ctx L.Base} {ι : Thin X D}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ex : Exits h D} {sent : R} {watch : E → Prop}

theorem dropStack (ρ : Env V Δ) (F : List Nat) :
    (stack ρ ++ F).drop (ctxWidth Δ) = F := by
  rw [← stack_length ρ]
  exact List.drop_left

def good (rt : Runtime L R E) (data : Bytes) {X : Type} : Relational.Out R E X → Prop
  | .inl e => rt.Reverts e data
  | .inr _ => True

def changes (rt : Runtime L R E) (cd : CallData) {X : Type} (sent : R)
    (st dst : World) : Relational.Out R E X → Prop
  | .inl _ => True
  | .inr (_,t) => rt.Refines t cd dst ∧ rt.Change sent t st dst

theorem changes.trans {X : Type} {out : Relational.Out R E X} {mid : R}
    (l : rt.Change sent mid st midSt) (r : changes rt cd mid midSt dst out) :
    changes rt cd sent st dst out := by
  cases out with
  | inl => exact True.intro
  | inr => exact ⟨r.1, rt.trans l r.2⟩

def result {S : Type u} {D : Ctx S} (ex : Exits h D) (F : List Nat) (a : Targets) (data : Bytes) :
    Relational.Out R E (ExitVal V D) → Result
  | .inl _ => .abort data
  | .inr (z,_) => ex.exit F a z

/-- Simulation at one admitted source state. Only the successful or cleanly
reverting paths require a target run. All transfers preserve the pinned suffix. -/
structure Implements (rt : Runtime L R E) (ex : Exits h D) (F : List Nat) (x : Block n)
    (s : List Nat) (sent : R) (f : Relational.Comp R E (ExitVal V D))
    (fuel : Fuel.Run R E (ExitVal V D)) (depth : Nat) (watch : E → Prop) : Prop where
  run : ∀ {cd out st data}, f sent out → rt.Refines sent cd st → good rt data out →
    ∃ dst, changes rt cd sent st dst out ∧
      ∀ a, x.Valid cd (rt.Allowed sent) s a (result ex F a data out) st dst
  progress : ∀ {cd st k}, fuel sent (k + depth) = none → rt.Refines sent cd st →
    ∀ {a code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → (x.falls ≠ none → (a 0).2 = stop) →
      Spends cd code (rt.Allowed sent) ⟨pc,s,st⟩ k

  trap : ∀ {cd st e}, f sent (.inl e) → watch e → rt.Refines sent cd st →
    ∀ {a code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → (x.falls ≠ none → (a 0).2 = stop) →
      AtForbidden cd code (rt.Allowed sent) ⟨pc,s,st⟩

theorem Implements.pure {x : Block n} {z : ExitVal V D}
    (ok : ∀ cd a st allowed, x.Valid cd allowed s a (ex.exit F a z) st st) :
    Implements rt ex F x s sent (Relational.ret z) (Fuel.ret z) 0 watch := by
  refine ⟨?_,(fun timeout => by cases timeout),fun h => by cases h.down.down⟩
  intro cd out st data run ref _
  cases run.down.down
  exact ⟨st, ⟨ref, rt.refl⟩, fun a => @ok cd a st (rt.Allowed sent)⟩

theorem Implements.prepend {x : Block n} {f : Relational.Comp R E (ExitVal V D)}
    {u : Fuel.Run R E (ExitVal V D)} {i : Nat}
    {p : Closed m n} (ok : Implements rt ex F x t sent f u i watch) (run : ∀ cd, Runs p cd s t g) :
    Implements rt ex F (x.before p g) s sent f u i watch := by
  constructor
  · intro cd out st data h ref admit
    obtain ⟨st', change, done⟩ := ok.run h ref admit
    exact ⟨st', change, fun a => Block.Valid.before (done a) run⟩
  · intro cd st k timeout ref a code pc stop p hits adj
    obtain ⟨_,first,last⟩ := p.before
    exact Spends.before ((run cd st first).mono (fun _ no => no.elim))
      (ok.progress timeout ref last hits adj)
  · intro cd st e path mark ref a code pc stop p hits adj
    obtain ⟨_,first,last⟩ := p.before
    exact AtForbidden.before ((run cd st first).mono (fun _ no => no.elim))
      (ok.trap path mark ref last hits adj)

/-- Code with an erased proof at its enclosing exits. -/
structure Chunk (n : Nat) (spec : Block n → Prop) where
  block : Block n
  sound : spec block

abbrev LoweredIn (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h D) (ι : Thin X D) (d : Command L X Γ)
    (watch : E → Prop := fun _ => False) :=
  Chunk (height h Γ) fun x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) {sent} {Q : Relational.Out R E (ExitVal V D) → Type q} {tot : Bool},
      Command.VerifyIn ops rt.spec tot ι Q d ρ sent →
      Implements rt ex F x (stack ρ ++ F) sent (d.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (d.evalIn (ElgotModel.fuel rt.machine ops) ι ρ) (loopDepth d) watch

abbrev TakenIn (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h D) (ι : Thin X D) (k : Consumer L A X Γ)
    (watch : E → Prop := fun _ => False) :=
  Chunk (height h Γ + width A) fun x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V D) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k ρ a sent →
      Implements rt ex F x (enc A a ++ (stack ρ ++ F)) sent (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ a) (bodyDepth k) watch

abbrev Lowered (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h D) (d : Command L D Γ)
    (watch : E → Prop := fun _ => False) := LoweredIn.{u,p,e,r,err,q} rt ops ex (.id D) d watch

abbrev Taken (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h D) (k : Consumer L A D Γ)
    (watch : E → Prop := fun _ => False) := TakenIn.{u,p,e,r,err,q} rt ops ex (.id D) k watch

end Sonatina.Typed.Lower
