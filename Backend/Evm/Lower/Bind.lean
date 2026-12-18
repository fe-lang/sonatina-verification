import Backend.Evm.Lower.Resident

/-!
# Binding pinned operands

A rebinding or projection of an immutable variable needs no instruction.
A new value fits either in the pinned stack window or in fresh slots.
Both layouts use the same field offsets, branch inputs and exit labels.
-/

set_option autoImplicit false
universe u p e r err q

namespace Sonatina.Typed.Lower.Spill
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {h n slots : Nat} {ex : Exits h Δ} {watch : E → Prop} {adj : Bool}

def aliasLet {pl : Placement Θ} (c : Cover [A] Γ Θ) {d : Command L (A :: Γ) X}
    (x : Cmd (Γ := A :: Γ) rt ops ex ι n ((c.split pl).1.1,(c.split pl).2) d watch adj) :
    Cmd rt ops ex ι n pl (.cut .var c (.muTilde d)) watch adj :=
  ⟨x.slots,x.block,by
    intro F hf ρ sent Q tot ver
    cases ver with
    | cut sub => cases sub with
      | muTilde body =>
        exact (x.sound hf _ body).alias fun hold => ⟨(hold.split c).1.1,(hold.split c).2⟩⟩

def aliasSplit {pl : Placement Θ} (c : Cover [.tensor A B] Γ Θ)
    (mask : Thin Γ₁ [A,B]) {d : Command L (Γ₁ ++ Γ) X}
    (x : Cmd rt ops ex ι n (Placement.fields (c.split pl).1.1 mask (c.split pl).2) d watch adj) :
    Cmd rt ops ex ι n pl (.cut .var c (fieldsBinder (Γ := Γ) mask d)) watch adj :=
  ⟨x.slots,x.block,by
    intro F hf ρ sent Q tot ver
    cases ver with
    | cut sub =>
      have body := fieldsProof (rt := rt) mask sub
      dsimp only [Command.evalIn, loopDepth]
      rw [fieldsEval, fieldsEval, fieldsDepth]
      exact (x.sound hf _ body).alias fun hold =>
        Located.fields (v := (c.split ρ).1.1) mask (hold.split c).1.1 (hold.split c).2⟩

def aliasDrop {pl : Placement Θ} (c : Cover [A] Γ Θ) {d : Command L Γ X}
    (x : Cmd rt ops ex ι n (c.split pl).2 d watch adj) :
    Cmd rt ops ex ι n pl (.cut .var c (.drop d)) watch adj :=
  ⟨x.slots,x.block,by
    intro F hf ρ sent Q tot ver
    cases ver with
    | cut sub => cases sub with
      | drop body => exact (x.sound hf _ body).alias fun hold => (hold.split c).2⟩

variable {pl : Placement Γ}

private theorem saveBefore {pl' : Placement Γ₁} {ρ : Env V Γ} {δ : Env V Γ₁}
    {sent : R} {f : Relational.Comp R E (ExitVal V Δ)}
    {u : Fuel.Run R E (ExitVal V Δ)} {depth : Nat} {x : Block h ex.ports adj}
    {xs F : List Nat} {size : Nat} (safe : SpillSafe rt 64)
    (op : Save n size h) (len : xs.length = size) (hf : F.length = h)
    (bind : ∀ {w}, Location.Holds (n+size) w F xs (.inMem n) →
      Located (n+size) w F ρ pl → Located (n+size) w F δ pl')
    (next : Sim rt ex F (n+size) slots pl' δ x F sent f u depth watch) :
    Sim rt ex F n (maxNat (n+size) slots) pl ρ (x.before op.code op.gas) (xs ++ F)
      sent f u depth watch := by
  refine next.before (Nat.le_add_right _ _) (maxR _ _) ?_
  intro cd st ref hold range
  obtain ⟨mid,run,payload,pr,stable⟩ := op.sound len hf range cd (rt.Allowed sent) st
  obtain ⟨ref',ch⟩ := safe.preserve ref stable
    (fun i bound => pr i (.inl (Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _))))
  have keeps := Keeps.save pr
  exact ⟨mid,run,ref',ch,keeps.widen (Nat.le_refl _) (maxL _ _),
    bind ⟨payload,by rw [len]; exact Nat.le_refl _⟩ (hold.keep keeps (Nat.le_add_right _ _))⟩

def receive {d : Command L (A :: Γ) X} (safe : SpillSafe rt 64)
    (x : Cmd (Γ := A :: Γ) rt ops ex ι (n + width A) (.inMem n, pl) d watch adj) :
    Option (Take rt ops ex ι n pl (.muTilde d) watch adj) := do
  let op ← save n (width A) h
  return ⟨maxNat (n + width A) x.slots,x.block.before op.code op.gas,by
    intro F hf ρ a sent Q tot ver
    cases ver with
    | muTilde sub =>
      exact saveBefore (Γ₁ := A :: Γ) (pl' := (.inMem n,pl)) (δ := (a,ρ)) safe op
        (encLength A a) hf (fun head tail => ⟨head,tail⟩) (x.sound hf _ sub)⟩

def pin {d : Command L (A :: Γ) X}
    (x : Cmd (Γ := A :: Γ) rt ops (ex.lift (width A)) ι n (.onStack h,pl) d watch adj) :
    Take rt ops ex ι n pl (.muTilde d) watch adj :=
  ⟨x.slots,x.block,by
    intro F hf ρ a sent Q tot ver
    cases ver with
    | muTilde sub =>
      exact Sim.extend (encLength A a) hf (x.sound (pushed (encLength A a) hf) _ sub)
        (fun hold => ⟨⟨[],F,hf,rfl⟩,hold.push _ (fun _ _ => rfl)⟩)⟩

def unpack (safe : SpillSafe rt 64) (mask : Thin Γ₁ [A,B]) {d : Command L (Γ₁ ++ Γ) X}
    (x : Cmd rt ops ex ι (n + width (.tensor A B)) (Placement.fields (.inMem n) mask pl) d watch adj) :
    Option (Take rt ops ex ι n pl (fieldsBinder (Γ := Γ) mask d) watch adj) := do
  let op ← save n (width (.tensor A B)) h
  return ⟨maxNat (n + width (.tensor A B)) x.slots,x.block.before op.code op.gas,by
    intro F hf ρ a sent Q tot ver
    have sub := fieldsProof (rt := rt) mask ver
    rw [fieldsEval, fieldsEval, fieldsDepth]
    exact saveBefore safe op (encLength _ _) hf (Located.fields (v := a) mask) (x.sound hf _ sub)⟩

def pinFields (mask : Thin Γ₁ [A,B]) {d : Command L (Γ₁ ++ Γ) X}
    (x : Cmd rt ops (ex.lift (width (.tensor A B))) ι n
      (Placement.fields (.onStack h) mask pl) d watch adj) :
    Take rt ops ex ι n pl (fieldsBinder (Γ := Γ) mask d) watch adj :=
  ⟨x.slots,x.block,by
    intro F hf ρ a sent Q tot ver
    have sub := fieldsProof (rt := rt) mask ver
    rw [fieldsEval, fieldsEval, fieldsDepth]
    exact Sim.extend (encLength _ a) hf (x.sound (pushed (encLength _ a) hf) _ sub)
      (fun hold => Located.fields (v := a) mask ⟨[],F,hf,rfl⟩ (hold.push _ (fun _ _ => rfl)))⟩

def discard {d : Command L Γ X} (x : Cmd rt ops ex ι n pl d watch adj) :
    Option (Take rt ops ex ι n pl (.drop (A := A) d) watch adj) := do
  let pop ← release h 0 (width A)
  return ⟨x.slots,x.block.before pop.code pop.gas,by
    intro F hf ρ a sent Q tot ver
    cases ver with
    | drop sub =>
      exact Implements.prepend (x.sound hf _ sub) fun cd => pop.sound cd (s := []) rfl (encLength A a) hf⟩

private abbrev Arm (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ)
    (n : Nat) (pl : Placement Γ) (k : Consumer L A Γ X) (m : Nat) (watch : E → Prop) (adj : Bool) :=
  Plan (h + m) ex.ports adj fun slots x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Γ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k ρ a sent →
      Sim rt ex F n slots pl ρ x (zeros (m - width A) ++ (enc A a ++ F)) sent
        (k.evalIn (ElgotModel.rel rt.machine ops) ι ρ a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι ρ a) (bodyDepth k) watch

private def arm {k : Consumer L A Γ X} (x : Take rt ops ex ι n pl k watch adj)
    (m : Nat) (fits : width A ≤ m) : Option (Arm rt ops ex ι n pl k m watch adj) := do
  let pop ← unpad A h m fits
  return ⟨x.slots,x.block.before pop.code pop.gas,by
    intro F hf ρ a sent Q tot sub
    exact Implements.prepend (x.sound hf _ _ sub) fun cd => pop.sound cd hf a⟩

def choice (path : Trail) {pl : Placement Θ} {l : Consumer L A Γ Y} {r : Consumer L B Γ₁ Z}
    (u : Cover Y Z X) (w : Fin 32) (c : Cover Γ Γ₁ Θ)
    (x : Take rt ops ex (u.thinLeft.comp ι) n (c.split pl).1 l watch false)
    (y : Take rt ops ex (u.thinRight.comp ι) n (c.split pl).2 r watch adj) :
    Checked (Take rt ops ex ι n pl (.caseSum l c u r) watch adj) := do
  let a ← checked (.caseLeft :: path) .stackReach (arm x _ (maxL _ (width B)))
  let b ← checked (.caseRight :: path) .stackReach (arm y _ (maxR (width A) _))
  return ⟨maxNat a.slots b.slots,Block.branch w a.block b.block,by
    intro F hf ρ v sent Q tot ver
    cases ver with
    | inl sub =>
      rename_i val
      have lenS := armLength val hf (maxL _ (width B))
      have sim := a.sound hf _ _ sub
      dsimp only [enc,Sum.elim,List.cons_append]
      rw [cat]
      exact Implements.left (outer := frame F n (maxNat a.slots b.slots) pl ρ) sim ⟨fun held => (Located.split held c).1,fun h => h,
        fun keep => Keeps.widen keep (Nat.le_refl n) (maxL a.slots b.slots)⟩ lenS w
    | inr sub =>
      rename_i val
      have lenS := armLength val hf (maxR (width A) _)
      have sim := b.sound hf _ _ sub
      dsimp only [enc,Sum.elim,List.cons_append]
      rw [cat]
      exact Implements.right (outer := frame F n (maxNat a.slots b.slots) pl ρ) sim ⟨fun held => (Located.split held c).2,fun h => h,
        fun keep => Keeps.widen keep (Nat.le_refl n) (maxR a.slots b.slots)⟩ lenS w⟩

end Sonatina.Typed.Lower.Spill
