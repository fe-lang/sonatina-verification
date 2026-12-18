import Backend.Evm.Lower.Resident

/-!
# Binding in a memory-resident environment

Each entry binds a fresh contiguous payload. A masked tensor split
projects its two offsets into the body without reading either field.
A branch sees only its own support and consumes only its own padding.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower.Spill
open Prelude Binding Sequent

section
variable {S : Type u} {A B : Ty S} {Γ Γ₁ : Ctx S} {pl : Slots Γ} {n : Nat}

/-- The mask is applied to the offsets in the same order as to the source values. -/
def fields (n : Nat) (mask : Thin Γ₁ [A,B]) (pl : Slots Γ) : Slots (Γ₁ ++ Γ) :=
  All.append (mask.select (n,n + width A,⟨⟩)) pl

private theorem selectSlots {w : World} {ρ : Env V Γ}
    (hold : SlotsHold n w ρ pl) (mask : Thin Γ₁ Γ) :
    SlotsHold n w (mask.select ρ) (mask.select pl) := by
  induction mask with
  | nil => exact True.intro
  | keep _ ih => exact ⟨hold.1,hold.2.1,ih hold.2.2⟩
  | skip _ ih => exact ih hold.2.2

private theorem appendSlots {w : World} {ρ : Env V Γ} {δ : Env V Γ₁} {p : Slots Γ₁}
    (head : SlotsHold n w δ p) (tail : SlotsHold n w ρ pl) :
    SlotsHold n w (All.append δ ρ) (All.append p pl) := by
  induction Γ₁ with
  | nil => exact tail
  | cons A Γ₁ ih => exact ⟨head.1,head.2.1,ih head.2.2⟩

private theorem holdFields {i : Nat} {w : World} {ρ : Env V Γ} {v : Val V (.tensor A B)}
    (mask : Thin Γ₁ [A,B]) (bound : i + width (.tensor A B) ≤ n)
    (head : Stored w i (enc (.tensor A B) v)) (tail : SlotsHold n w ρ pl) :
    SlotsHold n w (All.append (mask.select (v.1,v.2,⟨⟩)) ρ) (fields i mask pl) := by
  have parts := Stored.append (xs := enc A v.1) (ys := enc B v.2) |>.mp head
  rw [encLength] at parts
  refine appendSlots (selectSlots ?_ mask) tail
  exact ⟨parts.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) bound,parts.2,
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _)) bound,True.intro⟩

end

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {ex : Exits 0 Δ} {n slots : Nat}

/-! A variable already has a stable address. Both a rebinding and a
masked destructuring can reuse it without any load or write-back. -/

def aliasLet {pl : Slots Θ} (c : Cover [A] Γ Θ) {d : Command L (A :: Γ) X}
    (x : Cmd (Γ := A :: Γ) rt ops ex ι n ((c.split pl).1.1,(c.split pl).2) d) :
    Cmd rt ops ex ι n pl (.cut .var c (.muTilde d)) :=
  ⟨x.slots,x.block,by
    intro ρ sent Q tot ver
    cases ver with
    | cut sub => cases sub with
      | muTilde body =>
        refine ⟨?_,?_⟩
        · intro cd out st data path ref ok hold
          have pair := hold.split c
          exact (x.sound _ body).run path ref ok ⟨pair.1.1,pair.1.2.1,pair.2⟩
        · intro cd st i timeout ref hold
          have pair := hold.split c
          exact (x.sound _ body).progress timeout ref ⟨pair.1.1,pair.1.2.1,pair.2⟩⟩

def aliasSplit {pl : Slots Θ} (c : Cover [.tensor A B] Γ Θ)
    (mask : Thin Γ₁ [A,B]) {d : Command L (Γ₁ ++ Γ) X}
    (x : Cmd rt ops ex ι n (fields (c.split pl).1.1 mask (c.split pl).2) d) :
    Cmd rt ops ex ι n pl (.cut .var c (fieldsBinder (Γ := Γ) mask d)) :=
  ⟨x.slots,x.block,by
    intro ρ sent Q tot ver
    cases ver with
    | cut sub =>
      have body := fieldsProof (rt := rt) mask sub
      dsimp only [Command.evalIn, loopDepth]
      rw [fieldsEval, fieldsEval, fieldsDepth]
      refine ⟨?_,?_⟩
      · intro cd out st data path ref ok hold
        have pair := hold.split c
        exact (x.sound _ body).run path ref ok
          (holdFields (v := (c.split ρ).1.1) mask pair.1.2.1 pair.1.1 pair.2)
      · intro cd st i timeout ref hold
        have pair := hold.split c
        exact (x.sound _ body).progress timeout ref
          (holdFields (v := (c.split ρ).1.1) mask pair.1.2.1 pair.1.1 pair.2)⟩

def aliasDrop {pl : Slots Θ} (c : Cover [A] Γ Θ) {d : Command L Γ X}
    (x : Cmd rt ops ex ι n (c.split pl).2 d) :
    Cmd rt ops ex ι n pl (.cut .var c (.drop d)) :=
  ⟨x.slots,x.block,by
    intro ρ sent Q tot ver
    cases ver with
    | cut sub => cases sub with
      | drop body =>
        refine ⟨?_,?_⟩
        · intro cd out st data path ref ok hold
          exact (x.sound _ body).run path ref ok (hold.split c).2
        · intro cd st i timeout ref hold
          exact (x.sound _ body).progress timeout ref (hold.split c).2⟩

variable {pl : Slots Γ}

private theorem saveBefore {pl' : Slots Γ₁} {ρ : Env V Γ} {δ : Env V Γ₁}
    {sent : R} {f : Relational.Comp R E (ExitVal V Δ)}
    {u : Fuel.Run R E (ExitVal V Δ)} {depth : Nat} {x : Block 0}
    {xs : List Nat} {size : Nat} (safe : SpillSafe rt 64)
    (op : Save n size 0) (len : xs.length = size)
    (bind : ∀ {u}, Stored u n xs → SlotsHold (n+size) u ρ pl → SlotsHold (n+size) u δ pl')
    (next : Sim rt ex (n+size) slots pl' δ x [] sent f u depth) :
    Sim rt ex n (maxNat (n+size) slots) pl ρ (x.before op.code op.gas) xs sent f u depth := by
  constructor
  · intro cd out st data path ref ok hold range a code pc stop placed hits adj
    obtain ⟨_,first,rest⟩ := Placed.before placed
    have live : StackRanged (xs ++ []) := by rw [nilR]; exact range
    obtain ⟨mid,run,payload,pr,stable⟩ :=
      op.sound (s := []) len rfl live cd (rt.Allowed sent) st
    rw [nilR] at run
    obtain ⟨g,le,step⟩ := run first
    obtain ⟨ref',ch⟩ := safe.preserve ref stable
      (fun i bound => pr i (.inl (Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _))))
    have keeps := Keeps.save pr
    obtain ⟨dst,change,preserved,finish⟩ := next.run path ref' ok
      (bind payload (hold.keep keeps (Nat.le_add_right _ _))) StackRanged.nil rest hits adj
    exact ⟨dst,changes.trans ch change,
      (keeps.widen (Nat.le_refl _) (maxL _ _)).trans
        (preserved.widen (Nat.le_add_right _ _) (maxR _ _)),
      Finishes.step step le finish⟩
  · intro cd st k timeout ref hold range a code pc stop placed hits adj
    obtain ⟨_,first,rest⟩ := Placed.before placed
    have live : StackRanged (xs ++ []) := by rw [nilR]; exact range
    obtain ⟨mid,run,payload,pr,stable⟩ :=
      op.sound (s := []) len rfl live cd (rt.Allowed sent) st
    rw [nilR] at run
    obtain ⟨g,le,step⟩ := run first
    obtain ⟨ref',ch⟩ := safe.preserve ref stable
      (fun i bound => pr i (.inl (Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _))))
    have keeps := Keeps.save pr
    exact Spends.before step ((next.progress timeout ref'
      (bind payload (hold.keep keeps (Nat.le_add_right _ _))) StackRanged.nil rest hits adj).mono
      (rt.allowedMono ch))

def receive {d : Command L (A :: Γ) X} (safe : SpillSafe rt 64)
    (x : Cmd (Γ := A :: Γ) rt ops ex ι (n + width A) (n, pl) d) :
    Option (Take rt ops ex ι n pl (.muTilde d)) := do
  let op ← save n (width A) 0
  return ⟨maxNat (n + width A) x.slots,x.block.before op.code op.gas,by
    intro ρ a sent Q tot ver
    cases ver with
    | muTilde sub =>
      exact saveBefore (Γ₁ := A :: Γ) (pl' := (n,pl)) (δ := (a,ρ)) safe op (encLength A a)
        (fun head tail => ⟨head,Nat.le_refl _,tail⟩) (x.sound _ sub)⟩

def unpack (safe : SpillSafe rt 64) (mask : Thin Γ₁ [A,B]) {d : Command L (Γ₁ ++ Γ) X}
    (x : Cmd rt ops ex ι (n + width (.tensor A B)) (fields n mask pl) d) :
    Option (Take rt ops ex ι n pl (fieldsBinder (Γ := Γ) mask d)) := do
  let op ← save n (width (.tensor A B)) 0
  return ⟨maxNat (n + width (.tensor A B)) x.slots,x.block.before op.code op.gas,by
    intro ρ a sent Q tot ver
    have sub := fieldsProof (rt := rt) mask ver
    rw [fieldsEval, fieldsEval, fieldsDepth]
    exact saveBefore safe op (encLength _ _) (holdFields (v := a) mask (Nat.le_refl _)) (x.sound _ sub)⟩

private theorem pureBefore {ρ : Env V Γ} {sent : R} {f : Relational.Comp R E (ExitVal V Δ)}
    {u : Fuel.Run R E (ExitVal V Δ)} {depth : Nat}
    {i j g : Nat} {p : Closed i j} {x : Block j} {s t : List Nat}
    (next : Sim rt ex n slots pl ρ x t sent f u depth) (run : ∀ cd, Runs p cd s t g) :
    Sim rt ex n slots pl ρ (x.before p g) s sent f u depth := by
  constructor
  · intro cd out st data path ref ok hold range a code pc stop placed hits adj
    obtain ⟨_,first,rest⟩ := Placed.before placed
    have step := run cd st first
    obtain ⟨dst,ch,keep,finish⟩ := next.run path ref ok hold (StackRanged.reachesIn range step) rest hits adj
    exact ⟨dst,ch,keep,Finishes.prepend (step.mono (fun _ h => h.elim)) finish⟩
  · intro cd st k timeout ref hold range a code pc stop placed hits adj
    obtain ⟨_,first,rest⟩ := Placed.before placed
    have step := run cd st first
    exact Spends.before (step.mono (fun _ h => h.elim))
      (next.progress timeout ref hold (StackRanged.reachesIn range step) rest hits adj)

def discard {d : Command L Γ X} (x : Cmd rt ops ex ι n pl d) :
    Option (Take rt ops ex ι n pl (.drop (A := A) d)) := do
  let pop ← release 0 0 (width A)
  return ⟨x.slots,x.block.before pop.code pop.gas,by
    intro ρ a sent Q tot ver
    cases ver with
    | drop sub =>
      refine pureBefore (x.sound _ sub) ?_
      intro cd
      have run : Runs _ cd _ _ _ := pop.sound cd (F := []) (s := []) rfl (encLength A a) rfl
      rw [nilR (enc _ _)] at run
      exact @run⟩

private abbrev Arm (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits 0 Δ) (ι : Thin X Δ)
    (n : Nat) (pl : Slots Γ) (k : Consumer L A Γ X) (m : Nat) :=
  Plan (0 + m) fun slots x =>
    ∀ (ρ : Env V Γ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k ρ a sent →
      Sim rt ex n slots pl ρ x (zeros (m - width A) ++ enc A a) sent
        (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ a) (bodyDepth k)

private def arm {k : Consumer L A Γ X} (x : Take rt ops ex ι n pl k)
    (m : Nat) (fits : width A ≤ m) : Option (Arm rt ops ex ι n pl k m) := do
  let pop ← release (0 + width A) 0 (m - width A)
  have e : 0 + width A + (m - width A) + 0 = 0 + m := by
    rw [Nat.add_zero,Nat.add_assoc,Nat.add_comm (width A),diffAdd fits]
  let f := cast (congr (congrArg Closed e) (Eq.refl _)) pop.code
  return ⟨x.slots,x.block.before f pop.gas,by
    intro ρ a sent Q tot sub
    refine pureBefore (x.sound _ _ sub) ?_
    intro cd
    exact Runs.reindex (pop.sound cd (s := []) rfl (zlen _)
      ((encLength A a).trans (Nat.zero_add _).symm)) e rfl⟩

def choice (path : Trail) {pl : Slots Θ} {l : Consumer L A Γ Y} {r : Consumer L B Γ₁ Z}
    (u : Cover Y Z X)
    (w : Fin 32) (c : Cover Γ Γ₁ Θ) (x : Take rt ops ex (u.thinLeft.comp ι) n (c.split pl).1 l)
    (y : Take rt ops ex (u.thinRight.comp ι) n (c.split pl).2 r) :
    Checked (Take rt ops ex ι n pl (.caseSum l c u r)) := do
  let a ← checked (.caseLeft :: path) .stackReach (arm x _ (maxL _ (width B)))
  let b ← checked (.caseRight :: path) .stackReach (arm y _ (maxR (width A) _))
  let u ← checked path .exitHeightMismatch (unite a.block.live b.block.live)
  if eq : a.block.falls = none then
    return ⟨maxNat a.slots b.slots,Block.branch w a.block b.block eq u,by
      intro ρ v sent Q tot ver
      cases ver with
      | inl sub =>
        refine ⟨?_,?_⟩
        · intro cd out st data path ref ok hold range t code pc stop placed hits _
          obtain ⟨_,_,_,_,_,test,left,_⟩ := Block.paths placed
          obtain ⟨dst,ch,kept,finish⟩ := (a.sound _ _ sub).run path ref ok (hold.split c).1
            range.tail left (u.hits hits).1 (by rw [eq]; intro h; exact False.elim (h rfl))
          refine ⟨dst,ch,kept.widen (Nat.le_refl _) (maxL _ _),
            Finishes.prepend (test.runJumpiZero ?_ cd st) (finish.weaken worstLeft)⟩
          rw [len,zlen,encLength,diffAdd (maxL _ _)]
          exact (Nat.zero_add _).symm
        · intro cd st k timeout ref hold range t code pc stop placed hits _
          obtain ⟨_,_,_,_,_,test,left,_⟩ := Block.paths placed
          refine Spends.before (test.runJumpiZero ?_ cd st)
            ((a.sound _ _ sub).progress (timeout_mono (maxL _ _) timeout) ref (hold.split c).1
              range.tail left (u.hits hits).1 (by rw [eq]; intro h; exact False.elim (h rfl)))
          rw [len,zlen,encLength,diffAdd (maxL _ _)]
          exact (Nat.zero_add _).symm
      | inr sub =>
        refine ⟨?_,?_⟩
        · intro cd out st data path ref ok hold range t code pc stop placed hits adj
          obtain ⟨_,_,_,hit,mark,test,_,right⟩ := Block.paths placed
          obtain ⟨dst,ch,kept,finish⟩ := (b.sound _ _ sub).run path ref ok (hold.split c).2
            range.tail right (u.hits hits).2 adj
          refine ⟨dst,ch,kept.widen (Nat.le_refl _) (maxR _ _),
            Finishes.prepend (test.runJumpiNonzero ?_ hit (x := 1) (by decide) cd st)
              ((Finishes.prepend (runDest mark ?_ cd st) finish).weaken worstRight)⟩
          · rw [len,zlen,encLength,diffAdd (maxR _ _)]
            exact (Nat.zero_add _).symm
          · rw [len,zlen,encLength,diffAdd (maxR _ _)]
            exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) right.entry
        · intro cd st k timeout ref hold range t code pc stop placed hits adj
          obtain ⟨_,_,_,hit,mark,test,_,right⟩ := Block.paths placed
          refine Spends.before ((test.runJumpiNonzero ?_ hit (x := 1) (by decide) cd st).trans
            (runDest mark ?_ cd st))
            ((b.sound _ _ sub).progress (timeout_mono (maxR _ _) timeout) ref (hold.split c).2
              range.tail right (u.hits hits).2 adj)
          · rw [len,zlen,encLength,diffAdd (maxR _ _)]
            exact (Nat.zero_add _).symm
          · rw [len,zlen,encLength,diffAdd (maxR _ _)]
            exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) right.entry⟩
  else .error ⟨path.reverse, .exitHeightMismatch⟩

end Sonatina.Typed.Lower.Spill
