import Backend.Evm.Lower.Resident

/-!
# Mixed stack and memory operands

In straight-line tails the live stack window stays pinned below the
temporaries. Pure bindings extend it without changing any earlier
location. The exit releases the window beneath its payload. A deeper
read than the selected window permits declines this placement.
-/
set_option autoImplicit false
universe u p e r err q
namespace Sonatina.Typed.Lower.Spill
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
    {ex : Exits 0 Δ} {n h : Nat}

abbrev Mixed (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits 0 Δ) (ι : Thin X Δ)
    (n h : Nat) (pl : Placement Γ) (d : Command L Γ X) :=
  Plan h fun slots x =>
    ∀ (ρ : Env V Γ) {sent} {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Command.VerifyIn ops rt.spec tot ι Q d ρ sent → ∀ {s : List Nat}, s.length = h →
      SimAt rt ex n slots (fun w => Located n w s ρ pl) x s sent
        (d.evalIn (ElgotModel.rel rt.machine ops) ι ρ)
        (d.evalIn (ElgotModel.fuel rt.machine ops) ι ρ) (loopDepth d)

private def extend {pl : Placement Θ} {p : Producer L A Γ} {d : Command L (A :: Γ₁) X}
    (safe : SpillSafe rt 64) (c : Cover Γ Γ₁ Θ) (arg : MixedRead ops p (c.split pl).1 h)
    (next : Mixed (Γ := A :: Γ₁) rt ops ex ι n (h+width A) (.onStack h, (c.split pl).2) d) :
    Mixed rt ops ex ι n h pl (.cut p c (.muTilde d)) :=
  ⟨next.slots,next.block.before arg.code arg.gas, by
    intro ρ sent Q tot v s hs
    cases v with
    | cut sub => cases sub with
      | muTilde body =>
        refine ⟨?_,?_⟩
        · intro cd out st data path ref ok held ranged a code pc stop placed hits adj
          obtain ⟨_,first,tail⟩ := Placed.before placed
          have pair := held.split c
          obtain ⟨t,read,mem,stable⟩ := arg.run cd (rt.Allowed sent) hs _ pair.1
          obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
          obtain ⟨g,le,run⟩ := read first
          let value := p.evalVal V ops (c.split ρ).1
          obtain ⟨dst,change,kept,done⟩ := (next.sound _ body (pushed (encLength _ value) hs)).run
            path valid ok ⟨⟨[],s,hs,rfl⟩,pair.2.push _ (fun j _ => congrFun mem j)⟩
            (ranged.reachesIn run) tail hits adj
          exact ⟨dst,changes.trans ch change,(Keeps.scratch (fun j _ => congrFun mem j)).trans kept,
            Finishes.step run le done⟩
        · intro cd st k timeout ref held ranged a code pc stop placed hits adj
          obtain ⟨_,first,tail⟩ := Placed.before placed
          have pair := held.split c
          obtain ⟨t,read,mem,stable⟩ := arg.run cd (rt.Allowed sent) hs _ pair.1
          obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
          obtain ⟨g,le,run⟩ := read first
          let value := p.evalVal V ops (c.split ρ).1
          refine Spends.before run (Spends.mono ?_ (rt.allowedMono ch))
          exact (next.sound _ body (pushed (encLength _ value) hs)).progress timeout valid
            ⟨⟨[],s,hs,rfl⟩,pair.2.push _ (fun j _ => congrFun mem j)⟩ (ranged.reachesIn run) tail hits adj⟩

private def deliver {pl : Placement Θ} {p : Producer L A Γ}
    (safe : SpillSafe rt 64) (c : Cover Γ [] Θ) (arg : MixedRead ops p (c.split pl).1 h)
    {ι : Thin [A] Δ} (target : Arrival ex (ι.embed .here)) (clear : Release 0 (width A) h) :
    Mixed rt ops ex ι n h pl (.cut p c .covar) :=
  let e := congrArg (· + width A) (Nat.zero_add h)
  let pop := cast (congr (congrArg Closed e) rfl) clear.code
  ⟨n,(target.block.before pop clear.gas).before arg.code arg.gas,by
    intro ρ sent Q tot _ s hs
    refine ⟨?_,fun timeout => by cases timeout⟩
    intro cd out st data path ref _ held _ a code pc stop placed hits adj
    cases path.down.down
    obtain ⟨_,first,rest⟩ := Placed.before placed
    obtain ⟨_,drop,last⟩ := Placed.before rest
    obtain ⟨t,read,mem,stable⟩ := arg.run cd (rt.Allowed sent) hs _ (held.split c).1
    obtain ⟨valid,ch⟩ := safe.preserve ref stable (fun j _ => congrFun mem j)
    obtain ⟨g,le,run⟩ := read first
    let value := p.evalVal V ops (c.split ρ).1
    have trim : Runs _ cd _ _ _ := Runs.reindex
      (clear.sound cd (encLength _ value) hs (F := []) rfl) e rfl
    rw [nilR s] at trim
    have done := target.sound [] rfl value cd a t (rt.Allowed sent) last hits adj
    rw [← Thin.injectExit_here ι] at done
    exact ⟨t,⟨valid,ch⟩,.scratch (fun j _ => congrFun mem j),
      Finishes.step run le (Finishes.prepend ((trim t drop).mono fun _ bad => bad.elim) done)⟩⟩

set_option backward.match.sparseCases false in
def mixed {α : Type} (compiler : PureCompiler (L := L) ops) (safe : SpillSafe rt 64)
    (w : Fin 32) (ex : Exits 0 Δ) (n : Nat) (limit : Nat) (adj : Bool) :
    {Γ X : Ctx L.Base} → (ι : Thin X Δ) → (h : Nat) → (pl : Placement Γ) → (d : Command L Γ X) →
    (Mixed.{u,p,e,r,err,q} rt ops ex ι n h pl d → Search α) → Search α
  | _, [A], ι, h, pl, .cut p c .covar, done =>
    match transfer w ex (ι.embed .here) adj, release 0 (width A) h with
    | some x, some pop => .more fun _ => mixedProducer [] compiler p (c.split pl).1 h fun arg =>
        .more fun _ => done (deliver (ι := ι) safe c arg x pop)
    | _, _ => reject [] .stackReach
  | _, _, ι, h, pl, .cut (A := A) (Γ₂ := Γ₁) p c (.muTilde d), done =>
    if h + width A ≤ limit ∧ 0 < width A then
      .more fun _ => mixed compiler safe w ex n limit adj (Γ := A :: Γ₁) ι (h + width A)
        (.onStack h,(c.split pl).2) d fun x => .more fun _ =>
        mixedProducer [] compiler p (c.split pl).1 h fun arg =>
          .more fun _ => done (extend safe c arg x)
    else reject [] .stackReach
  | _, _, _, _, _, _, _ => reject [] .stackReach

def takeMixed {pl : Slots Γ} {d : Command L (A :: Γ) X}
    (x : Mixed (Γ := A :: Γ) rt ops ex ι n (0+width A) (.onStack 0, Slots.place pl) d) :
    Take rt ops ex ι n pl (.muTilde d) :=
  ⟨x.slots,x.block,by
    intro ρ v sent Q tot proof
    cases proof with
    | muTilde body =>
      have sim := x.sound _ body ((encLength _ v).trans (Nat.zero_add _).symm)
      refine ⟨?_,?_⟩
      · intro cd out st data path ref ok holds
        exact sim.run path ref ok ⟨⟨[],[],rfl,(nilR _).symm⟩,holds.located _⟩
      · intro cd st k timeout ref holds
        exact sim.progress timeout ref ⟨⟨[],[],rfl,(nilR _).symm⟩,holds.located _⟩⟩

end Sonatina.Typed.Lower.Spill
