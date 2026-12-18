import Backend.Evm.Lower.Progress

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

section
variable {S : Type u} {Δ : Ctx S} {n h l : Nat}

def ExitDesc.exit (cs : List Nat) (h : Nat) (F : List Nat) : {Δ : Ctx S} → (xs : All ExitDesc Δ) →
    Labels (ports xs ++ cs) → ExitVal V Δ → Result
  | [], _, _, z => z.elim
  | A :: _, (.label j,xs), t, z =>
    Sum.elim (fun x => .jump t.1.2 (enc A x ++ F.drop (h-j))) (exit cs h F xs t.2) z
  | _ :: _, (.terminal rc,xs), t, z =>
    Sum.elim (fun x => .ret (rc.encode x)) (exit cs h F xs t) z

def Exits.exit (ex : Exits h Δ) (F : List Nat) (t : Labels ex.ports) (z : ExitVal V Δ) :=
  ExitDesc.exit (ex.library.map Entry.height) h F ex.descs t z

theorem Exits.terminal_exit (rc : All ReturnCode Δ) (lib : List Entry) (F : List Nat)
    (a : Labels (Exits.terminal rc h lib).ports) (z : ExitVal V Δ) :
    (Exits.terminal rc h lib).exit F a z = .ret (encodeReturns rc z) := by
  induction Δ with
  | nil => exact z.elim
  | cons _ _ ih =>
    cases z with
    | inl => rfl
    | inr y => exact ih rc.2 a y

private theorem trim_lift {j : Nat} (xs F : List Nat) (hl : xs.length = l) (b : j ≤ h) :
    (xs ++ F).drop (h + l - j) = F.drop (h-j) := by
  subst l
  have assoc : ∀ {m k : Nat}, k ≤ m → ∀ a, a + m - k = a + (m-k) := by
    intro m k le
    induction k generalizing m with
    | zero => exact fun _ => rfl
    | succ k ih =>
      cases m with
      | zero => cases le
      | succ m =>
        intro a
        rw [Nat.add_succ, Nat.succ_sub_succ, Nat.succ_sub_succ]
        exact ih (Nat.le_of_succ_le_succ le) a
  rw [Nat.add_comm h,assoc b]
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,List.drop_succ_cons]
    exact ih

theorem Exits.exit_lift (ex : Exits h Δ) (xs F : List Nat) (a : Labels ex.ports)
    (z : ExitVal V Δ) (hl : xs.length = l) (_hf : F.length = h) :
    (ex.lift l).exit (xs ++ F) a z = ex.exit F a z := by
  induction Δ with
  | nil => exact z.elim
  | cons A Δ ih =>
    rcases ex with ⟨⟨d,ds⟩,ok,lib⟩
    have e := ih (⟨ds,ok.2,lib⟩ : Exits h Δ)
    cases d <;> cases z with
    | inl =>
      dsimp only [exit,lift,ExitDesc.exit,Sum.elim]
      all_goals
        have eq := trim_lift xs F hl ok.1
        dsimp only [ExitDesc.targetH] at eq
        rw [eq]
    | inr y => exact e _ y

theorem Exits.exit_outer {A : Ty S} (ex : Exits h Δ) {Γ : Ctx S}
    (ρ : Env V Γ) (F : List Nat) (a : Labels ex.ports)
    (z : ExitVal V Δ) (hf : F.length = h) (b : Nat × Nat) :
    (ex.push (A := A) Γ).exit (stack ρ ++ F) (pushTarget b a) (.inr z) =
      ex.exit F a z := by
  have e := ex.exit_lift (stack ρ) F a z (stack_length ρ) hf
  dsimp only [exit,push,ExitDesc.exit,Sum.elim,pushTarget]
  rw [heightWidth]
  exact e

theorem Exits.exit_head {A : Ty S} (ex : Exits h Δ) {Γ : Ctx S} (F : List Nat)
    (a : Labels ex.ports) (x : Val V A) (b : Nat × Nat) :
    (ex.push (A := A) Γ).exit F (pushTarget b a) (.inl x) = .jump b.2 (enc A x ++ F) := by
  dsimp only [exit,push,ExitDesc.exit,Sum.elim,pushTarget]
  rw [Nat.sub_self,List.drop_zero]
end

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ad : Bool} {ex : Exits h Δ} {sent : R} {watch : E → Prop}

theorem dropStack (ρ : Env V Γ₁) (F : List Nat) :
    (stack ρ ++ F).drop (ctxWidth Γ₁) = F := by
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

def result {S : Type u} {Δ : Ctx S} (ex : Exits h Δ) (F : List Nat) (a : Labels ex.ports) (data : Bytes) :
    Relational.Out R E (ExitVal V Δ) → Result
  | .inl _ => .abort data
  | .inr (z,_) => ex.exit F a z

/-- Physical invariants indexed by the current placement. The compact ABI
requires no memory ownership or word-range premise. When pinning slots,
the stack must be ranged and the caller's live cells must remain valid. -/
structure FrameRule where
  holds : World → Prop
  range : List Nat → Prop
  keeps : World → World → Prop
  refl : ∀ w, keeps w w
  trans : ∀ {w t dst}, keeps w t → keeps t dst → keeps w dst
  carry : ∀ {w t}, holds w → keeps w t → holds t
  step : ∀ {cd code allowed} {s t : Machine} {g}, range s.stack →
    Machine.ReachesIn cd code allowed s g t → range t.stack

def FrameRule.compact : FrameRule :=
  ⟨fun _ => True,fun _ => True,fun _ _ => True,fun _ => True.intro,fun x _ => x,
    fun h _ => h,fun h _ => h⟩

/-- The parent placement supplies both inputs. Each child preserves
all cells needed by the enclosing scope. -/
structure FrameRule.Part (parent child : FrameRule) : Prop where
  holds : ∀ {w}, parent.holds w → child.holds w
  range : ∀ {s}, parent.range s → child.range s
  keeps : ∀ {w t}, child.keeps w t → parent.keeps w t

theorem FrameRule.Part.id (r : FrameRule) : r.Part r :=
  ⟨fun h => h,fun h => h,fun h => h⟩

/-- Simulation at one admitted source state. Only the successful or cleanly
reverting paths require a target run. All transfers preserve the pinned suffix. -/
structure Implements (rt : Runtime L R E) (ex : Exits h Δ) (F : List Nat) (x : Block n ex.ports ad)
    (s : List Nat) (sent : R) (f : Relational.Comp R E (ExitVal V Δ))
    (fuel : Fuel.Run R E (ExitVal V Δ)) (depth : Nat) (watch : E → Prop)
    (frame : FrameRule := .compact) : Prop where
  run : ∀ {cd out st data}, f sent out → rt.Refines sent cd st → good rt data out →
    frame.holds st → frame.range s →
    ∀ {a : Labels ex.ports} {code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → ex.supplied code a → (x.falls ≠ none → firstPC a = stop) →
      ∃ dst, changes rt cd sent st dst out ∧ frame.keeps st dst ∧
        Finishes cd code (rt.Allowed sent) ⟨pc,s,st⟩ x.gas (result ex F a data out) dst
  progress : ∀ {cd st k}, fuel sent (k + depth) = none → rt.Refines sent cd st →
    frame.holds st → frame.range s →
    ∀ {a : Labels ex.ports} {code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → ex.supplied code a → (x.falls ≠ none → firstPC a = stop) →
      Spends cd code (rt.Allowed sent) ⟨pc,s,st⟩ k
  trap : ∀ {cd st e}, f sent (.inl e) → watch e → rt.Refines sent cd st →
    frame.holds st → frame.range s →
    ∀ {a : Labels ex.ports} {code pc stop}, Placed x.body code pc stop (project x.live a) →
      Hits code x.live a → ex.supplied code a → (x.falls ≠ none → firstPC a = stop) →
      AtForbidden cd code (rt.Allowed sent) ⟨pc,s,st⟩

theorem Implements.pure {frame : FrameRule} {x : Block n ex.ports ad} {z : ExitVal V Δ}
    (ok : ∀ cd a st allowed, x.Valid cd allowed s a (ex.exit F a z) st st) :
    Implements rt ex F x s sent (Relational.ret z) (Fuel.ret z) 0 watch frame := by
  refine ⟨?_,(fun timeout => by cases timeout),fun h => by cases h.down.down⟩
  intro cd out st data run ref _ _ _ a code pc stop p hits _ adj
  cases run.down.down
  exact ⟨st, ⟨ref, rt.refl⟩, frame.refl _,ok cd a st (rt.Allowed sent) p hits adj⟩

theorem Implements.prepend {frame : FrameRule} {x : Block n ex.ports ad} {f : Relational.Comp R E (ExitVal V Δ)}
    {u : Fuel.Run R E (ExitVal V Δ)} {i : Nat}
    {p : Closed m n} (ok : Implements rt ex F x t sent f u i watch frame) (run : ∀ cd, Runs p cd s t g) :
    Implements rt ex F (x.before p g) s sent f u i watch frame := by
  constructor
  · intro cd out st data h ref admit hold ranged a code pc stop p hits supply adj
    obtain ⟨_,first,last⟩ := p.before
    have step := run cd st first
    obtain ⟨st',change,keep,done⟩ := ok.run h ref admit hold (frame.step ranged step) last hits supply adj
    exact ⟨st',change,keep,Finishes.prepend (step.mono (fun _ no => no.elim)) done⟩
  · intro cd st k timeout ref hold ranged a code pc stop p hits supply adj
    obtain ⟨_,first,last⟩ := p.before
    have step := run cd st first
    exact Spends.before (step.mono (fun _ no => no.elim))
      (ok.progress timeout ref hold (frame.step ranged step) last hits supply adj)
  · intro cd st e path mark ref hold ranged a code pc stop p hits supply adj
    obtain ⟨_,first,last⟩ := p.before
    have step := run cd st first
    exact AtForbidden.before (step.mono (fun _ no => no.elim))
      (ok.trap path mark ref hold (frame.step ranged step) last hits supply adj)

/-- Code with an erased proof at its enclosing exits. -/
structure Chunk (n : Nat) (ps : List Nat) (adj : Bool) (spec : Block n ps adj → Prop) where
  block : Block n ps adj
  sound : spec block

abbrev LoweredIn (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ) (d : Command L Γ X)
    (watch : E → Prop := fun _ => False) (adj : Bool := false) :=
  Chunk (height h Γ) ex.ports adj fun x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) {sent} {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Command.VerifyIn ops rt.spec tot ι Q d ρ sent →
      Implements rt ex F x (stack ρ ++ F) sent (d.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (d.evalIn (ElgotModel.fuel rt.machine ops) ι ρ) (loopDepth d) watch

abbrev TakenIn (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ) (k : Consumer L A Γ X)
    (watch : E → Prop := fun _ => False) (adj : Bool := false) :=
  Chunk (height h Γ + width A) ex.ports adj fun x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k ρ a sent →
      Implements rt ex F x (enc A a ++ (stack ρ ++ F)) sent (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ a) (bodyDepth k) watch

abbrev Lowered (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (d : Command L Γ Δ)
    (watch : E → Prop := fun _ => False) (adj : Bool := false) := LoweredIn.{u,p,e,r,err,q} rt ops ex (.id Δ) d watch adj

abbrev Taken (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (k : Consumer L A Γ Δ)
    (watch : E → Prop := fun _ => False) (adj : Bool := false) := TakenIn.{u,p,e,r,err,q} rt ops ex (.id Δ) k watch adj

end Sonatina.Typed.Lower
