import Backend.Evm.Lower.Simulation

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ad : Bool} {watch : E → Prop} {ex : Exits h Δ} {sent : R}

/-- A path invoking the head carries exactly the captured environment.
Bypasses instead select a suffix of the enclosing frame. -/
theorem Implements.bind {outer left right : FrameRule} {d : Relational.Comp R E (ExitVal V (A :: Δ))}
    {f : Val V A → Relational.Comp R E (ExitVal V Δ)}
    {u : Fuel.Run R E (ExitVal V (A :: Δ))} {v : Val V A → Fuel.Run R E (ExitVal V Δ)}
    {i j : Nat} {body : Block n ((height h Γ₁ + width A) :: ex.ports) true} {y : Block n ex.ports ad}
    {k : Block (height h Γ₁ + width A) ex.ports ad} {ρ : Env V Γ₁} (hf : F.length = h)
    (parts : outer.Part left ∧ outer.Part right) (sim : Fuel.Sim d u)
    (x : Implements rt (.push Γ₁ ex) (stack ρ ++ F) body s sent d u i watch left)
    (handler : ∀ a mid, d sent (.inr (.inl a, mid)) →
      Implements rt ex F k (enc A a ++ (stack ρ ++ F)) mid (f a) (v a) j watch right)
    (glue : Links body k y) :
    Implements rt ex F y s sent (Relational.bind d (Sum.elim f Relational.ret))
      (Fuel.bind u (Sum.elim v Fuel.ret)) (maxNat i j) watch outer := by
  have lft := parts.1
  have rgt := parts.2
  refine ⟨?_,?_,?_⟩
  · rintro cd out st data ⟨mid,path,rest⟩ ref ok held range a code pc stop p hits supply adj
    obtain ⟨b, _, l, hl, eq, le, live⟩ := glue p hits adj
    cases mid with
    | inl e =>
      cases rest.down.down
      obtain ⟨dst,ch,keep,done⟩ := x.run path ref ok (lft.holds held) (lft.range range) l hl supply eq
      exact ⟨dst,ch,lft.keeps keep,done.weaken le⟩
    | inr v =>
      obtain ⟨item,mid⟩ := v
      obtain ⟨m,ch,keep,first⟩ := x.run (data := data) path ref True.intro
        (lft.holds held) (lft.range range) l hl supply eq
      have kept := lft.keeps keep
      cases item with
      | inr z =>
        cases rest.down.down
        change Finishes _ _ _ _ _ ((ex.push (A := A) Γ₁).exit (stack ρ ++ F) (pushTarget b a) (.inr z)) _ at first
        rw [Exits.exit_outer _ _ _ _ _ hf] at first
        exact ⟨m,ch,kept,first.weaken le⟩
      | inl v =>
        obtain ⟨g,bound,run⟩ := first
        dsimp only [result] at run
        erw [Exits.exit_head] at run
        change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc A v ++ (stack ρ ++ F), m⟩ at run
        obtain ⟨_,handlerAt,hr,ha,_,resume⟩ := live
        obtain ⟨dst,finish,high,done⟩ := (handler v mid path).run rest ch.1 ok
          (rgt.holds (outer.carry held kept)) (rgt.range (outer.step range run)) handlerAt hr supply ha
        refine ⟨dst,changes.trans ch.2 finish,outer.trans kept (rgt.keeps high),?_⟩
        obtain ⟨_,⟨g',limit,last⟩,lift⟩ := resume (pushed (encLength A v) (heightLen hf ρ)) bound
          (done.mono (rt.allowedMono ch.2))
        refine ⟨g+g',lift limit,?_⟩
        generalize result ex F a data out = z at last ⊢
        cases z
        · exact run.ends last
        · exact run.trans last
        · exact run.ends last
        · exact fun k hit => run.trans (last k hit)
  · intro cd st n timeout ref held range a code pc stop p hits supply adj
    obtain ⟨b,_,l,hl,eq,_,live⟩ := glue p hits adj
    change (u sent (n + maxNat i j)).bind (fun z => Fuel.resume (Sum.elim v Fuel.ret) z _) = none at timeout
    cases e : u sent (n + maxNat i j) with
    | none => exact x.progress (timeout_mono (maxL _ _) e) ref (lft.holds held) (lft.range range) l hl supply eq
    | some z =>
      rw [e] at timeout
      rcases z with err | ⟨val | z,mid⟩
      · contradiction
      · obtain ⟨path⟩ := (sim sent _).mpr ⟨_,e⟩
        obtain ⟨m,ch,keep,_,_,run⟩ := x.run (data := []) path ref True.intro
          (lft.holds held) (lft.range range) l hl supply eq
        dsimp only [result] at run
        erw [Exits.exit_head] at run
        change Machine.ReachesIn _ _ _ _ _ ⟨b.2, enc A val ++ (stack ρ ++ F),m⟩ at run
        obtain ⟨_,hp,hr,ha,go,_⟩ := live
        obtain ⟨_,enter⟩ := go (pushed (encLength A val) (heightLen hf ρ)) cd m (rt.Allowed sent)
        exact Spends.before (run.trans enter)
          (((handler val mid path).progress (timeout_mono (maxR _ _) timeout) ch.1
            (rgt.holds (outer.carry held (lft.keeps keep))) (rgt.range (outer.step range run))
            hp hr supply ha).mono (rt.allowedMono ch.2))
      · contradiction
  · rintro cd st e ⟨mid,path,rest⟩ mark ref held range a code pc stop p hits supply adj
    obtain ⟨b,_,l,hl,eq,_,live⟩ := glue p hits adj
    rcases mid with err | ⟨val | z,t⟩
    · cases rest.down.down
      exact x.trap path mark ref (lft.holds held) (lft.range range) l hl supply eq
    · obtain ⟨m,ch,keep,_,_,run⟩ := x.run (data := []) path ref True.intro
        (lft.holds held) (lft.range range) l hl supply eq
      dsimp only [result] at run
      erw [Exits.exit_head] at run
      change Machine.ReachesIn _ _ _ _ _ ⟨b.2,enc A val ++ (stack ρ ++ F),m⟩ at run
      obtain ⟨_,hp,hr,ha,go,_⟩ := live
      obtain ⟨_,enter⟩ := go (pushed (encLength A val) (heightLen hf ρ)) cd m (rt.Allowed sent)
      exact AtForbidden.before (run.trans enter)
        (((handler val t path).trap rest mark ch.1
          (rgt.holds (outer.carry held (lft.keeps keep))) (rgt.range (outer.step range run))
          hp hr supply ha).mono (rt.allowedMono ch.2))
    · cases rest.down.down

section
variable {ps : List Nat}

/-- Bind the first local port. Its height is the loop entry height by
construction. Adjacency is disabled for every back-edge. -/
def loopBlock {adj : Bool} (x : Block n (n :: ps) false) : Block n ps adj := by
  rcases x with ⟨_,i,f,ok,body,gas⟩
  cases f
  · cases i with
    | keep i => exact ⟨_,i,false,(fun no => nomatch no),.seq .jumpdest .backward body,none⟩
    | skip i => exact ⟨_,i,false,(fun no => nomatch no),.seq .jumpdest .backward (reserve n body),none⟩
  · exact False.elim (Bool.noConfusion (ok rfl))

theorem loopPlacement {x : Block n (n :: ps) false} {a : Labels ps}
    (p : Placed (loopBlock (adj := ad) x).body code pc stop
      (project (loopBlock (adj := ad) x).live a))
    (hits : Hits code (loopBlock (adj := ad) x).live a) :
    ∃ addr dest mid, Placed x.body code mid stop (project x.live (pushTarget (addr,dest) a)) ∧
      Hits code x.live (pushTarget (addr,dest) a) ∧
      ∀ {s : List Nat}, s.length = n → ∀ cd st allowed,
        ∃ g, Machine.ReachesIn cd code allowed ⟨pc,s,st⟩ g ⟨mid,s,st⟩ ∧
          dest = pc ∧ 0 < g := by
  rcases x with ⟨_,i,f,ok,body,gas⟩
  cases f
  · cases i with
    | keep i =>
      obtain ⟨addr,hit,mark,here⟩ := Placed.backLink p
      exact ⟨addr,pc,pc+1,here,⟨hit,hits⟩,fun hs cd st _ =>
        ⟨1,runDest mark (hs.symm ▸ here.entry) cd st,rfl,Nat.zero_lt_succ _⟩⟩
    | skip i =>
      obtain ⟨addr,hit,mark,here⟩ := Placed.backLink p
      exact ⟨addr,pc,pc+1,unreserve here,hits,fun hs cd st _ =>
        ⟨1,runDest mark (hs.symm ▸ here.entry) cd st,rfl,Nat.zero_lt_succ _⟩⟩
  · exact False.elim (Bool.noConfusion (ok rfl))

theorem loopGas {x : Block n (n :: ps) false} : (loopBlock (adj := ad) x).gas = none := by
  rcases x with ⟨_,i,f,ok,body,gas⟩
  cases f
  · cases i <;> rfl
  · exact False.elim (Bool.noConfusion (ok rfl))
end

/-- Re-enter the head with the invariant receipt from the actual preceding step. -/
theorem Implements.iter {frame : FrameRule}
    {body : Block (height h Γ₁ + width A) ((height h Γ₁ + width A) :: ex.ports) false}
    {f : Val V A → Relational.Comp R E (ExitVal V (A :: Δ))}
    {ρ : Env V Γ₁} (hf : F.length = h) {Inv : Val V A → R → Type q}
    {u : Val V A → Fuel.Run R E (ExitVal V (A :: Δ))} {depth : Nat}
    (sim : ∀ a s i out, u a s i = some out → Nonempty (f a s out))
    (step : ∀ v s, Inv v s →
      Implements rt (.push Γ₁ ex) (stack ρ ++ F) body
        (enc A v ++ (stack ρ ++ F)) s (f v) (u v) depth watch frame)
    (advance : ∀ v s, Inv v s → ∀ w mid, f v s (.inr (.inl w,mid)) → Inv w mid)
    (x : Val V A) (entry : Inv x sent) :
    Implements rt ex F (loopBlock (adj := ad) body) (enc A x ++ (stack ρ ++ F)) sent
      (Relational.iter f x) (Fuel.iter u x) (depth+1) watch frame := by
  constructor
  · intro cd out st data run ref ok hold range a code pc stop placed hits supply _
    obtain ⟨addr, dest, _, here, targets, enter⟩ := loopPlacement (x := body) (ad := ad) placed hits
    let inv := fun (v : Val V A × R) (z : Relational.Out R E (ExitVal V Δ)) =>
      PLift (Inv v.1 v.2 → ∀ w, rt.Refines v.2 cd w → good rt data z → frame.holds w →
        frame.range (enc A v.1 ++ (stack ρ ++ F)) →
        ∃ dst, changes rt cd v.2 w dst z ∧ frame.keeps w dst ∧
          Finishes cd code (rt.Allowed v.2) ⟨pc,enc A v.1 ++ (stack ρ ++ F),w⟩ none (result ex F a data z) dst)
    rw [loopGas]
    refine (Loop.elim (R := inv) ?_ ?_ run).down entry st ref ok hold range
    · rintro ⟨v,s⟩ z path
      refine ⟨?_⟩
      intro own w valid clean kept bounded
      have goodStep : good rt data (Relational.pack (A := Val V A) (.inl z)) := by
        cases z <;> exact clean
      obtain ⟨dst,ch,pr,done⟩ := (step v s own).run path valid goodStep kept bounded here targets supply
        (fun h => False.elim (h body.closedFall))
      obtain ⟨_,start,_⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      have last := (Finishes.prepend start done).weaken (a := none) (fun _ => True.intro)
      cases z with
      | inl => exact ⟨dst,ch,pr,last⟩
      | inr z =>
        change Finishes _ _ _ _ _ ((ex.push (A := A) Γ₁).exit (stack ρ ++ F)
          (pushTarget (addr,dest) a) (.inr z.1)) _ at last
        rw [Exits.exit_outer _ _ _ _ _ hf] at last
        exact ⟨dst,ch,pr,last⟩
    · rintro ⟨v,s⟩ ⟨y,mid⟩ z path ih
      refine ⟨?_⟩
      intro own w valid clean kept bounded
      obtain ⟨u,ch,pr,g,_,back⟩ := (step v s own).run (data := data) path valid True.intro
        kept bounded here targets supply (fun h => False.elim (h body.closedFall))
      dsimp only [result,Relational.pack] at back
      erw [Exits.exit_head] at back
      obtain ⟨dst,last,saved,done⟩ := ih.down (advance v s own y mid path) u ch.1 clean
        (frame.carry kept pr) (frame.step bounded back)
      obtain ⟨_,start,check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      exact ⟨dst,changes.trans ch.2 last,frame.trans pr saved,
        (Finishes.prepend (start.trans (by rw [check.1] at back; exact back)) (done.mono (rt.allowedMono ch.2))).weaken
          (fun _ => True.intro)⟩
  · intro cd st k timeout ref held range a code pc stop placed hits supply _
    obtain ⟨addr,dest,_,here,targets,enter⟩ := loopPlacement (x := body) (ad := ad) placed hits
    refine progressIter (rt := rt) (f := u) (n := depth)
      (Inv := fun v s w => Nonempty (Inv v s) ∧ rt.Refines s cd w ∧ frame.holds w ∧
        frame.range (enc A v ++ (stack ρ ++ F)))
      (entry := fun v w => ⟨pc,enc A v ++ (stack ρ ++ F),w⟩) ⟨⟨entry⟩,ref,held,range⟩ ?_ ?_ timeout
    · rintro v s w ⟨⟨own⟩,valid,hold,bounds⟩ i more
      obtain ⟨_,start,_⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      exact Spends.before start ((step v s own).progress more valid hold bounds here targets supply
        (fun h => False.elim (h body.closedFall)))
    · rintro v s w ⟨⟨own⟩,valid,hold,bounds⟩ y mid i run
      obtain ⟨path⟩ := sim v s _ _ run
      obtain ⟨g,start,check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      obtain ⟨next,ch,pr,r,_,back⟩ := (step v s own).run (data := []) path valid True.intro
        hold bounds here targets supply (fun h => False.elim (h body.closedFall))
      dsimp only [result,Relational.pack] at back
      erw [Exits.exit_head] at back
      obtain ⟨eq,pos⟩ := check
      rw [eq] at back
      exact ⟨next,g+r,⟨⟨advance v s own y mid path⟩,ch.1,frame.carry hold pr,
        frame.step bounds back⟩,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),
        start.trans back,rt.allowedMono ch.2⟩

  · intro cd st e path mark ref hold range a code pc stop placed hits supply _
    obtain ⟨addr,dest,_,here,targets,enter⟩ := loopPlacement (x := body) (ad := ad) placed hits
    let inv := fun (v : Val V A × R) (z : Relational.Out R E (ExitVal V Δ)) =>
      PLift (z = .inl e → Inv v.1 v.2 → ∀ w, rt.Refines v.2 cd w →
        frame.holds w → frame.range (enc A v.1 ++ (stack ρ ++ F)) →
        AtForbidden cd code (rt.Allowed v.2) ⟨pc,enc A v.1 ++ (stack ρ ++ F),w⟩)
    refine (Loop.elim (R := inv) ?_ ?_ path).down rfl entry st ref hold range
    · rintro ⟨v,s⟩ z last
      refine ⟨?_⟩
      rintro rfl own w valid held bounded
      obtain ⟨_,start,_⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      exact AtForbidden.before start ((step v s own).trap last mark valid held bounded
        here targets supply (fun h => False.elim (h body.closedFall)))
    · rintro ⟨v,s⟩ ⟨y,mid⟩ z next ih
      refine ⟨?_⟩
      intro hz own w valid held bounded
      obtain ⟨store,ch,pr,_,_,back⟩ := (step v s own).run (data := []) next valid True.intro
        held bounded here targets supply (fun h => False.elim (h body.closedFall))
      obtain ⟨_,start,check⟩ := enter (pushed (encLength A v) (heightLen hf ρ)) cd w (rt.Allowed s)
      dsimp only [result,Relational.pack] at back
      erw [Exits.exit_head,check.1] at back
      exact AtForbidden.before (start.trans back) ((ih.down hz (advance v s own y mid next)
        store ch.1 (frame.carry held pr) (frame.step bounded back)).mono (rt.allowedMono ch.2))

end Sonatina.Typed.Lower
