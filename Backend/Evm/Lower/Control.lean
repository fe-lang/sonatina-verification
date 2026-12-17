import Backend.Evm.Lower.Simulation

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ex : Exits h D} {sent : R}

/-- A path invoking the head carries exactly the captured environment.
Bypasses instead select a suffix of the enclosing frame. -/
theorem Implements.bind {d : Relational.Comp R E (ExitVal V (A :: D))}
    {f : Val V A → Relational.Comp R E (ExitVal V D)} {body y : Block n}
    {k : Block (height h Δ + width A)} {ρ : Env V Δ} (hf : F.length = h)
    (x : Implements rt (.push Δ ex) (stack ρ ++ F) body s sent d)
    (handler : ∀ v mid, d sent (.inr (.inl v, mid)) →
      Implements rt ex F k (enc A v ++ (stack ρ ++ F)) mid (f v))
    (glue : Links body k y) :
    Implements rt ex F y s sent (Relational.bind d (Sum.elim f Relational.ret)) := by
  rintro cd out st data ⟨mid, path, rest⟩ ref ok
  cases mid with
  | inl e =>
    cases rest.down.down
    obtain ⟨dst, ch, first⟩ := x path ref ok
    refine ⟨dst, ch, ?_⟩
    intro a code pc stop p hits adj
    obtain ⟨b, _, l, hl, eq, le, _⟩ := glue p hits adj
    exact Finishes.weaken (first (pushTarget b a) l hl eq) le
  | inr v =>
    obtain ⟨item, mid⟩ := v
    obtain ⟨m, ch, first⟩ := x (data := data) path ref True.intro
    cases item with
    | inr z =>
      cases rest.down.down
      refine ⟨m, ch, ?_⟩
      intro a code pc stop p hits adj
      obtain ⟨b, _, l, hl, eq, le, _⟩ := glue p hits adj
      have done := first (pushTarget b a) l hl eq
      change Finishes _ _ _ _ _ (ex.exit ((stack ρ ++ F).drop (ctxWidth Δ)) a z) _ at done
      rw [dropStack] at done
      exact done.weaken le
    | inl v =>
      obtain ⟨dst, finish, done⟩ := handler v mid path rest ch.1 ok
      refine ⟨dst, changes.trans ch.2 finish, ?_⟩
      intro a code pc stop p hits adj
      obtain ⟨b, _, l, hl, eq, _, live⟩ := glue p hits adj
      obtain ⟨g, le, run⟩ := first (pushTarget b a) l hl eq
      change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc A v ++ (stack ρ ++ F), m⟩ at run
      obtain ⟨_, handlerAt, hr, ha, resume⟩ := live (reachedPC l run)
      obtain ⟨_, done', lift⟩ := resume (pushed (encLength A v) (heightLen hf ρ)) le
        (Block.Valid.mono (done a) (rt.allowedMono ch.2) handlerAt hr ha)
      obtain ⟨a', le', last⟩ := done'
      refine ⟨g+a', lift le', ?_⟩
      generalize result ex F a data out = z at last ⊢
      cases z
      · exact run.ends last
      · exact run.trans last
      · exact run.ends last
      · exact fun k hit => run.trans (last k hit)

def Feedback {l t : List (Option Nat)}
    (body : Fragment n none ⟨[], ports l⟩) (head : Fragment n none ⟨[], ports t⟩) : Prop :=
  ∀ {code pc stop} {a : Targets}, Placed head code pc stop (project t a) → Hits code t a →
    ∃ addr mid, Placed body code mid stop (project l (pushTarget (addr,pc) a)) ∧
      Hits code l (pushTarget (addr,pc) a) ∧
      ∀ {s : List Nat}, s.length = n → ∀ cd st allowed,
        ∃ g, Machine.ReachesIn cd code allowed ⟨pc,s,st⟩ g ⟨mid,s,st⟩

/-- Bind the head import when used. If all paths exit or abort, the
body needs neither a destination marker nor a jump target. -/
def feedback {l : List (Option Nat)} (body : Fragment n none ⟨[], ports l⟩) :
    Option ((t : List (Option Nat)) ×
      {head : Fragment n none ⟨[], ports t⟩ // Feedback (l := l) (t := t) body head}) := by
  cases l with
  | nil =>
    exact some ⟨[], body, fun {_ pc _ _} p h =>
      ⟨0, pc, p, h, fun _ _ _ _ => ⟨0, .refl _⟩⟩⟩
  | cons i t =>
    cases i with
    | none =>
      exact some ⟨t, body, fun {_ pc _ _} p h =>
        ⟨0, pc, p, h, fun _ _ _ _ => ⟨0, .refl _⟩⟩⟩
    | some k =>
      by_cases eq : k = n
      · subst k
        refine some ⟨t, .seq .jumpdest .backward body, ?_⟩
        intro code pc stop a p hits
        obtain ⟨addr, hit, mark, here⟩ := Placed.backLink p
        exact ⟨addr, pc+1, here, ⟨hit,hits⟩, fun hs cd st _ =>
          ⟨1, runDest mark (hs.symm ▸ here.entry) cd (st)⟩⟩
      · exact none

/-- Re-enter the head with the invariant receipt from the actual preceding step. -/
theorem Implements.iter {l t : List (Option Nat)} {gas : Option Nat}
    {body : Fragment (height h Δ + width A) none ⟨[], ports l⟩}
    {head : Fragment (height h Δ + width A) none ⟨[], ports t⟩}
    (link : Feedback (l := l) (t := t) body head)
    {f : Val V A → Relational.Comp R E (ExitVal V (A :: D))}
    {ρ : Env V Δ} (hf : F.length = h) {Inv : Val V A → R → Type q}
    (step : ∀ v s, Inv v s →
      Implements rt (.push Δ ex) (stack ρ ++ F) ⟨l, none, body, gas⟩
        (enc A v ++ (stack ρ ++ F)) s (f v))
    (advance : ∀ v s, Inv v s → ∀ w mid, f v s (.inr (.inl w,mid)) → Inv w mid)
    (x : Val V A) (entry : Inv x sent) :
    Implements rt ex F ⟨t,none,head,none⟩ (enc A x ++ (stack ρ ++ F)) sent
      (Relational.iter f x) := by
  intro cd out st data run ref ok
  let headBlock : Block (height h Δ + width A) := ⟨t, none, head, none⟩
  let inv := fun (a : Val V A × R) (z : Relational.Out R E (ExitVal V D)) =>
    PLift (Inv a.1 a.2 → ∀ st, rt.Refines a.2 cd st → good rt data z →
      ∃ dst, changes rt cd a.2 st dst z ∧ ∀ u,
        headBlock.Valid cd (rt.Allowed a.2) (enc A a.1 ++ (stack ρ ++ F)) u
          (result ex F u data z) st dst)
  refine (Loop.elim (R := inv) ?_ ?_ run).down entry st ref ok
  · rintro ⟨v,s⟩ z path
    refine ⟨?_⟩
    intro own src valid clean
    have goodStep : good rt data (Relational.pack (A := Val V A) (.inl z)) := by
      cases z <;> exact clean
    obtain ⟨dst, ch, done⟩ := step v s own path valid goodStep
    refine ⟨dst, by cases z <;> exact ch, ?_⟩
    intro u code pc stop p hits _
    obtain ⟨addr, _, here, targets, enter⟩ := link p hits
    obtain ⟨_, enter⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd src (rt.Allowed s)
    have last := done (pushTarget (addr,pc) u) here targets (fun h => False.elim (h rfl))
    have endRun := (Finishes.prepend enter last).weaken (a := none) (fun _ => True.intro)
    cases z with
    | inl => exact endRun
    | inr z =>
      change Finishes _ _ _ _ _ (ex.exit ((stack ρ ++ F).drop (ctxWidth Δ)) u z.1) _ at endRun
      rw [dropStack] at endRun
      exact endRun
  · rintro ⟨v,s⟩ ⟨w,mid⟩ z path ih
    refine ⟨?_⟩
    intro own src valid clean
    obtain ⟨store, ch, first⟩ := step v s own (data := data) path valid True.intro
    obtain ⟨dst, last, done⟩ := ih.down (advance v s own w mid path) store ch.1 clean
    refine ⟨dst, changes.trans ch.2 last, ?_⟩
    intro u code pc stop p hits adj
    obtain ⟨addr, _, here, targets, enter⟩ := link p hits
    obtain ⟨_, enter⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd src (rt.Allowed s)
    obtain ⟨g, _, back⟩ := first (pushTarget (addr,pc) u) here targets (fun h => False.elim (h rfl))
    change Machine.ReachesIn _ _ _ _ _ ⟨pc, enc A w ++ (stack ρ ++ F), store⟩ at back
    have rest := (done u p hits adj).mono (rt.allowedMono ch.2)
    exact (Finishes.prepend (enter.trans back) rest).weaken (fun _ => True.intro)

end Sonatina.Typed.Lower
