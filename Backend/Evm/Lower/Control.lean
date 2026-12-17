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
variable {watch : E → Prop} {ex : Exits h D} {sent : R}

/-- A path invoking the head carries exactly the captured environment.
Bypasses instead select a suffix of the enclosing frame. -/
theorem Implements.bind {d : Relational.Comp R E (ExitVal V (A :: D))}
    {f : Val V A → Relational.Comp R E (ExitVal V D)}
    {u : Fuel.Run R E (ExitVal V (A :: D))} {v : Val V A → Fuel.Run R E (ExitVal V D)}
    {i j : Nat} {body y : Block n}
    {k : Block (height h Δ + width A)} {ρ : Env V Δ} (hf : F.length = h)
    (sim : Fuel.Sim d u)
    (x : Implements rt (.push Δ ex) (stack ρ ++ F) body s sent d u i watch)
    (handler : ∀ a mid, d sent (.inr (.inl a, mid)) →
      Implements rt ex F k (enc A a ++ (stack ρ ++ F)) mid (f a) (v a) j watch)
    (glue : Links body k y) :
    Implements rt ex F y s sent (Relational.bind d (Sum.elim f Relational.ret))
      (Fuel.bind u (Sum.elim v Fuel.ret)) (maxNat i j) watch := by
  refine ⟨?_,?_,?_⟩
  · rintro cd out st data ⟨mid, path, rest⟩ ref ok
    cases mid with
    | inl e =>
      cases rest.down.down
      obtain ⟨dst, ch, first⟩ := x.run path ref ok
      refine ⟨dst, ch, ?_⟩
      intro a code pc stop p hits adj
      obtain ⟨b, _, l, hl, eq, le, _⟩ := glue p hits adj
      exact Finishes.weaken (first (pushTarget b a) l hl eq) le
    | inr v =>
      obtain ⟨item, mid⟩ := v
      obtain ⟨m, ch, first⟩ := x.run (data := data) path ref True.intro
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
        obtain ⟨dst, finish, done⟩ := (handler v mid path).run rest ch.1 ok
        refine ⟨dst, changes.trans ch.2 finish, ?_⟩
        intro a code pc stop p hits adj
        obtain ⟨b, _, l, hl, eq, _, live⟩ := glue p hits adj
        obtain ⟨g, le, run⟩ := first (pushTarget b a) l hl eq
        change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc A v ++ (stack ρ ++ F), m⟩ at run
        obtain ⟨_, handlerAt, hr, ha, _, resume⟩ := live (reachedPC l run)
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
  · intro cd st n timeout ref a code pc stop p hits adj
    obtain ⟨b,_,l,hl,eq,_,live⟩ := glue p hits adj
    change (u sent (n + maxNat i j)).bind (fun z => Fuel.resume (Sum.elim v Fuel.ret) z _) = none at timeout
    cases e : u sent (n + maxNat i j) with
    | none => exact x.progress (timeout_mono (maxL _ _) e) ref l hl eq
    | some z =>
      rw [e] at timeout
      rcases z with err | ⟨val | z,mid⟩
      · contradiction
      · obtain ⟨path⟩ := (sim sent _).mpr ⟨_,e⟩
        obtain ⟨m,ch,first⟩ := x.run (data := []) path ref True.intro
        obtain ⟨g,_,run⟩ := first (pushTarget b a) l hl eq
        change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc A val ++ (stack ρ ++ F),m⟩ at run
        obtain ⟨_,hp,hr,ha,go,_⟩ := live (reachedPC l run)
        obtain ⟨_,enter⟩ := go (pushed (encLength A val) (heightLen hf ρ)) cd m (rt.Allowed sent)
        exact Spends.before (run.trans enter)
          (((handler val mid path).progress (timeout_mono (maxR _ _) timeout) ch.1 hp hr ha).mono
            (rt.allowedMono ch.2))
      · contradiction

  · rintro cd st e ⟨mid,path,rest⟩ mark ref a code pc stop p hits adj
    obtain ⟨b,_,l,hl,eq,_,live⟩ := glue p hits adj
    rcases mid with err | ⟨val | z,t⟩
    · cases rest.down.down
      exact x.trap path mark ref l hl eq
    · obtain ⟨m,ch,first⟩ := x.run (data := []) path ref True.intro
      obtain ⟨g,_,run⟩ := first (pushTarget b a) l hl eq
      change Machine.ReachesIn _ _ _ _ _ ⟨b.2,enc A val ++ (stack ρ ++ F),m⟩ at run
      obtain ⟨_,hp,hr,ha,go,_⟩ := live (reachedPC l run)
      obtain ⟨_,enter⟩ := go (pushed (encLength A val) (heightLen hf ρ)) cd m (rt.Allowed sent)
      exact AtForbidden.before (run.trans enter)
        (((handler val t path).trap rest mark ch.1 hp hr ha).mono (rt.allowedMono ch.2))
    · cases rest.down.down

def Feedback {l t : List (Option Nat)}
    (body : Fragment n none ⟨[], ports l⟩) (head : Fragment n none ⟨[], ports t⟩) : Prop :=
  ∀ {code pc stop} {a : Targets}, Placed head code pc stop (project t a) → Hits code t a →
    ∃ addr dest mid, Placed body code mid stop (project l (pushTarget (addr,dest) a)) ∧
      Hits code l (pushTarget (addr,dest) a) ∧
      ∀ {s : List Nat}, s.length = n → ∀ cd st allowed,
        ∃ g, Machine.ReachesIn cd code allowed ⟨pc,s,st⟩ g ⟨mid,s,st⟩ ∧
          (dest ≤ code.length → dest = pc ∧ 0 < g)

/-- Bind the head import when used. If all paths exit or abort, the
body needs neither a destination marker nor a jump target. -/
def feedback {l : List (Option Nat)} (body : Fragment n none ⟨[], ports l⟩) :
    Option ((t : List (Option Nat)) ×
      {head : Fragment n none ⟨[], ports t⟩ // Feedback (l := l) (t := t) body head}) := by
  cases l with
  | nil =>
    exact some ⟨[], body, fun {code pc _ _} p h =>
      ⟨0, code.length+1, pc, p, h, fun _ _ _ _ =>
        ⟨0, .refl _, fun bad => False.elim (Nat.not_succ_le_self _ bad)⟩⟩⟩
  | cons i t =>
    cases i with
    | none =>
      exact some ⟨t, body, fun {code pc _ _} p h =>
        ⟨0, code.length+1, pc, p, h, fun _ _ _ _ =>
        ⟨0, .refl _, fun bad => False.elim (Nat.not_succ_le_self _ bad)⟩⟩⟩
    | some k =>
      by_cases eq : k = n
      · subst k
        refine some ⟨t, .seq .jumpdest .backward body, ?_⟩
        intro code pc stop a p hits
        obtain ⟨addr, hit, mark, here⟩ := Placed.backLink p
        exact ⟨addr, pc, pc+1, here, ⟨hit,hits⟩, fun hs cd st _ =>
          ⟨1, runDest mark (hs.symm ▸ here.entry) cd st, fun _ => ⟨rfl,Nat.zero_lt_succ _⟩⟩⟩
      · exact none

/-- Re-enter the head with the invariant receipt from the actual preceding step. -/
theorem Implements.iter {l t : List (Option Nat)} {gas : Option Nat}
    {body : Fragment (height h Δ + width A) none ⟨[], ports l⟩}
    {head : Fragment (height h Δ + width A) none ⟨[], ports t⟩}
    (link : Feedback (l := l) (t := t) body head)
    {f : Val V A → Relational.Comp R E (ExitVal V (A :: D))}
    {ρ : Env V Δ} (hf : F.length = h) {Inv : Val V A → R → Type q}
    {u : Val V A → Fuel.Run R E (ExitVal V (A :: D))} {depth : Nat}
    (sim : ∀ a s i out, u a s i = some out → Nonempty (f a s out))
    (step : ∀ v s, Inv v s →
      Implements rt (.push Δ ex) (stack ρ ++ F) ⟨l, none, body, gas⟩
        (enc A v ++ (stack ρ ++ F)) s (f v) (u v) depth watch)
    (advance : ∀ v s, Inv v s → ∀ w mid, f v s (.inr (.inl w,mid)) → Inv w mid)
    (x : Val V A) (entry : Inv x sent) :
    Implements rt ex F ⟨t,none,head,none⟩ (enc A x ++ (stack ρ ++ F)) sent
      (Relational.iter f x) (Fuel.iter u x) (depth+1) watch := by
  refine ⟨?_,?_,?_⟩
  · intro cd out st data run ref ok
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
      obtain ⟨dst, ch, done⟩ := (step v s own).run path valid goodStep
      refine ⟨dst, by cases z <;> exact ch, ?_⟩
      intro u code pc stop p hits _
      obtain ⟨addr, dest, _, here, targets, enter⟩ := link p hits
      obtain ⟨_, enter, check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd src (rt.Allowed s)
      have last := done (pushTarget (addr,dest) u) here targets (fun h => False.elim (h rfl))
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
      obtain ⟨store, ch, first⟩ := (step v s own).run (data := data) path valid True.intro
      obtain ⟨dst, last, done⟩ := ih.down (advance v s own w mid path) store ch.1 clean
      refine ⟨dst, changes.trans ch.2 last, ?_⟩
      intro u code pc stop p hits adj
      obtain ⟨addr, dest, _, here, targets, enter⟩ := link p hits
      obtain ⟨_, enter, check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd src (rt.Allowed s)
      obtain ⟨g, _, back⟩ := first (pushTarget (addr,dest) u) here targets (fun h => False.elim (h rfl))
      change Machine.ReachesIn _ _ _ _ _ ⟨dest, enc A w ++ (stack ρ ++ F), store⟩ at back
      rw [(check (reachedPC here back)).1] at back
      have rest := (done u p hits adj).mono (rt.allowedMono ch.2)
      exact (Finishes.prepend (enter.trans back) rest).weaken (fun _ => True.intro)
  · intro cd st n timeout ref a code pc stop placed hits _
    obtain ⟨addr,dest,_,here,targets,enter⟩ := link placed hits
    refine progressIter (rt := rt) (f := u) (n := depth)
      (Inv := fun v s w => Nonempty (Inv v s) ∧ rt.Refines s cd w)
      (entry := fun v w => ⟨pc,enc A v ++ (stack ρ ++ F),w⟩) ⟨⟨entry⟩,ref⟩ ?_ ?_ timeout
    · rintro v s w ⟨⟨own⟩,valid⟩ k more
      obtain ⟨_,start,_⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      exact Spends.before start ((step v s own).progress more valid here targets
        (fun h => False.elim (h rfl)))
    · rintro v s w ⟨⟨own⟩,valid⟩ y mid i run
      obtain ⟨path⟩ := sim v s _ _ run
      obtain ⟨store,ch,first⟩ := (step v s own).run (data := []) path valid True.intro
      obtain ⟨g,start,check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      obtain ⟨r,_,back⟩ := first (pushTarget (addr,dest) a) here targets (fun h => False.elim (h rfl))
      change Machine.ReachesIn _ _ _ _ _ ⟨dest, enc A y ++ (stack ρ ++ F),store⟩ at back
      obtain ⟨eq,pos⟩ := check (reachedPC here back)
      rw [eq] at back
      exact ⟨store,g+r,⟨⟨advance v s own y mid path⟩,ch.1⟩,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),
        start.trans back,rt.allowedMono ch.2⟩

  · intro cd st e path mark ref a code pc stop placed hits _
    obtain ⟨addr,dest,_,here,targets,enter⟩ := link placed hits
    let inv := fun (v : Val V A × R) (z : Relational.Out R E (ExitVal V D)) =>
      PLift (z = .inl e → Inv v.1 v.2 → ∀ w, rt.Refines v.2 cd w →
        AtForbidden cd code (rt.Allowed v.2) ⟨pc,enc A v.1 ++ (stack ρ ++ F),w⟩)
    refine (Loop.elim (R := inv) ?_ ?_ path).down rfl entry st ref
    · rintro ⟨v,s⟩ z last
      refine ⟨?_⟩
      rintro rfl own w valid
      obtain ⟨_,start,_⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      exact AtForbidden.before start ((step v s own).trap last mark valid here targets
        (fun h => False.elim (h rfl)))
    · rintro ⟨v,s⟩ ⟨y,mid⟩ z next ih
      refine ⟨?_⟩
      intro hz own w valid
      obtain ⟨store,ch,first⟩ := (step v s own).run (data := []) next valid True.intro
      obtain ⟨_,start,check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      obtain ⟨_,_,back⟩ := first (pushTarget (addr,dest) a) here targets (fun h => False.elim (h rfl))
      change Machine.ReachesIn _ _ _ _ _ ⟨dest,enc A y ++ (stack ρ ++ F),store⟩ at back
      rw [(check (reachedPC here back)).1] at back
      exact AtForbidden.before (start.trans back) ((ih.down hz (advance v s own y mid next)
        store ch.1).mono (rt.allowedMono ch.2))

end Sonatina.Typed.Lower
