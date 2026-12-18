import Backend.Evm.Lower.Transfer
import Backend.Evm.Lower.Operands

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ X Y Z : Ctx L.Base} {ι : Thin X Δ}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ad : Bool} {watch : E → Prop} {ex : Exits h Δ}

def receive {d : Command L (A :: Γ) X} (x : LoweredIn rt ops ex ι d watch ad) :
    TakenIn rt ops ex ι (.muTilde d) watch ad :=
  ⟨x.block, by
    intro F hf ρ a sent Q tot v
    cases v with
    | muTilde sub =>
      have sim := @x.sound F hf (a,ρ) sent Q tot sub
      dsimp only [stack] at sim
      rw [cat] at sim
      exact @sim⟩

private theorem heightAppend {S : Type u} (h : Nat) (Γ₁ Γ : Ctx S) :
    height (height h Γ) Γ₁ = height h (Γ₁ ++ Γ) := by
  induction Γ₁ with
  | nil => rfl
  | cons A Γ₁ ih => exact congrArg (· + width A) ih

private theorem stackAppend {S : Type u} {Γ₁ Γ : Ctx S} (τ : Env V Γ₁) (ρ : Env V Γ) :
    stack (All.append τ ρ) = stack τ ++ stack ρ := by
  induction Γ₁ with
  | nil => rfl
  | cons A Γ₁ ih =>
    change enc A τ.1 ++ stack (All.append τ.2 ρ) = (enc A τ.1 ++ stack τ.2) ++ _
    rw [ih, cat]

/-- The three tensor binders use a common physical projection. A fourth,
empty projection consumes the pair via a regular drop. -/
def fieldsBinder (mask : Thin Γ₁ [A,B]) (d : Command L (Γ₁ ++ Γ) X) : Consumer L (.tensor A B) Γ X :=
  match mask with
  | .keep (.keep .nil) => .splitBoth d
  | .keep (.skip .nil) => .splitFst d
  | .skip (.keep .nil) => .splitSnd d
  | .skip (.skip .nil) => .drop d

theorem fieldsEval (M : ElgotModel L) (mask : Thin Γ₁ [A,B]) (d : Command L (Γ₁ ++ Γ) X)
    (ρ : Env M.ValBase Γ) (a : Val M.ValBase (.tensor A B)) :
    (fieldsBinder mask d).evalIn M ι ρ a =
      d.evalIn M ι (All.append (mask.select (a.1,a.2,⟨⟩)) ρ) := by
  cases mask <;> rename_i t <;> cases t <;> rename_i h <;> cases h <;> rfl

theorem fieldsDepth (mask : Thin Γ₁ [A,B]) (d : Command L (Γ₁ ++ Γ) X) :
    bodyDepth (fieldsBinder (Γ := Γ) mask d) = loopDepth d := by
  cases mask <;> rename_i t <;> cases t <;> rename_i h <;> cases h <;> rfl

def fieldsProof {ρ : Env V Γ} {a : Val V (.tensor A B)} {sent : R} {tot : Bool}
    {Q : Relational.Out R E (ExitVal V Δ) → Type q} (mask : Thin Γ₁ [A,B])
    {d : Command L (Γ₁ ++ Γ) X}
    (v : Consumer.VerifyIn ops rt.spec tot ι Q (fieldsBinder mask d) ρ a sent) :
    Command.VerifyIn ops rt.spec tot ι Q d (All.append (mask.select (a.1,a.2,⟨⟩)) ρ) sent := by
  cases mask <;> rename_i t <;> cases t <;> rename_i h <;> cases h <;>
    cases v <;> assumption

/-- A pair is already laid out as two consecutive fields. Apply the same
support projection as for a case arm, pinning the entire outer environment.
Keeping both fields costs zero instructions. -/
def unpack (mask : Thin Γ₁ [A, B]) {d : Command L (Γ₁ ++ Γ) X} (x : LoweredIn rt ops ex ι d watch ad) :
    Option (TakenIn rt ops ex ι (fieldsBinder (Γ := Γ) mask d) watch ad) := do
  let project ← trimCtx mask (height h Γ) 0
  have i : height (height h Γ) [A, B] = height h Γ + width (.tensor A B) := by
    change height h Γ + width B + width A = height h Γ + (width A + width B)
    rw [Nat.add_assoc, Nat.add_comm (width B)]
  let o := heightAppend h Γ₁ Γ
  let code := cast (congr (congrArg Closed i) o) project.code
  return ⟨x.block.before code project.gas, by
    intro F hf ρ a sent Q tot v
    have sub := fieldsProof (rt := rt) mask v
    rw [fieldsEval, fieldsEval, fieldsDepth]
    apply Implements.prepend (x.sound hf _ sub)
    intro cd
    have run : Runs _ cd _ _ _ :=
      project.sound cd (p := []) (heightLen hf ρ) rfl ⟨a.1, a.2, ⟨⟩⟩
    rw [stackAppend, cat]
    change Runs _ _ ((enc A a.1 ++ enc B a.2) ++ _) _ _
    dsimp only [stack, List.nil_append] at run
    rw [nilR (enc B _)] at run
    exact Runs.reindex run i o⟩

def discard {d : Command L Γ X} (x : LoweredIn rt ops ex ι d watch ad) :
    Option (TakenIn rt ops ex ι (.drop (A := A) d) watch ad) := do
  let pop ← release (height h Γ) 0 (width A)
  return ⟨x.block.before pop.code pop.gas, by
    intro F hf ρ a sent Q tot v
    cases v with
    | drop sub =>
      exact Implements.prepend (x.sound hf ρ sub)
        (fun cd => pop.sound cd (s := []) rfl (encLength _ _) (heightLen hf ρ))⟩

/-- Eliminate the leading zeros of one branch without touching its suffix.
The suffix can contain either movable operands or pinned captures. -/
structure Unpad {S : Type u} (A : Ty S) (h n : Nat) where
  code : Closed (h + n) (h + width A)
  gas : Nat
  sound : ∀ cd {F : List Nat}, F.length = h → ∀ a : Val V A,
    Runs code cd (zeros (n - width A) ++ (enc A a ++ F)) (enc A a ++ F) gas

def unpad {S : Type u} (A : Ty S) (h n : Nat) (fits : width A ≤ n) :
    Option (Unpad A h n) := do
  let pop ← release (h + width A) 0 (n - width A)
  have e : h + width A + (n - width A) + 0 = h + n := by
    rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm (width A), diffAdd fits]
  let f := cast (congr (congrArg Closed e) (Eq.refl _)) pop.code
  return ⟨f,pop.gas,fun cd _ hf a =>
    Runs.reindex (pop.sound cd (s := []) rfl (zlen _) (pushed (encLength A a) hf)) e rfl⟩

theorem armLength {S : Type u} {A : Ty S} (a : Val V A) (hf : F.length = h)
    (fits : width A ≤ m) : (zeros (m - width A) ++ (enc A a ++ F)).length = h + m := by
  rw [len,zlen,len,encLength,hf,Nat.add_comm (width A),Nat.add_comm,
    Nat.add_assoc,Nat.add_comm (width A),diffAdd fits]

abbrev Arm (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h Δ) (ι : Thin X Δ)
    (k : Consumer L A Γ X) (i : Thin Γ Θ) (n : Nat) (watch : E → Prop) (adj : Bool) :=
  Chunk (height h Θ + n) ex.ports adj fun x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Θ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V Δ) → Type q} {tot : Bool},
      Consumer.VerifyIn ops rt.spec tot ι Q k (i.select ρ) a sent →
      Implements rt ex F x (zeros (n - width A) ++ (enc A a ++ (stack ρ ++ F))) sent
        (k.evalIn (ElgotModel.rel rt.machine ops) ι (i.select ρ) a)
        (k.evalIn (ElgotModel.fuel rt.machine ops) ι (i.select ρ) a) (bodyDepth k) watch

/-- Project the case support once, after removing only the padding of
this arm. Shared captures remain beneath the argument in either branch. -/
def arm {k : Consumer L A Γ X} (x : TakenIn rt ops ex ι k watch ad)
    (i : Thin Γ Θ) (n : Nat) (fits : width A ≤ n) : Option (Arm rt ops ex ι k i n watch ad) := do
  let project ← trimCtx i h (width A)
  let pop ← unpad A (height h Θ) n fits
  return ⟨(x.block.before project.code project.gas).before pop.code pop.gas, by
    intro F hf ρ a sent Q tot v
    exact Implements.prepend (Implements.prepend (x.sound hf _ a v)
      (fun cd => project.sound cd hf (encLength A a) ρ)) (fun cd => pop.sound cd (heightLen hf ρ) a)⟩

section
variable {outer child : FrameRule} {sent : R} {s F : List Nat} {i j : Nat}
  {l : Block n ex.ports false} {r : Block n ex.ports ad}
  {f : Relational.Comp R E (ExitVal V Δ)} {u : Fuel.Run R E (ExitVal V Δ)}

theorem Implements.left (sim : Implements rt ex F l s sent f u i watch child)
    (part : outer.Part child) (lenS : s.length = n) (w : Fin 32) :
    Implements rt ex F (Block.branch w l r) (0 :: s) sent f u (maxNat i j) watch outer := by
  refine ⟨?_,?_,?_⟩
  · intro cd out st data path ref ok hold range t code pc stop placed hits supply _
    obtain ⟨_,_,_,_,_,test,left,_⟩ := Block.paths placed
    have jump := test.runJumpiZero lenS cd st (allowed := rt.Allowed sent)
    obtain ⟨dst,ch,kept,finish⟩ := sim.run path ref ok (part.holds hold)
      (part.range (outer.step range jump)) left (Block.hits (w := w) (l := l) (r := r) hits).1 supply
      (fun no => (no l.closedFall).elim)
    exact ⟨dst,ch,part.keeps kept,Finishes.prepend jump (finish.weaken worstLeft)⟩
  · intro cd st k timeout ref hold range t code pc stop placed hits supply _
    obtain ⟨_,_,_,_,_,test,left,_⟩ := Block.paths placed
    have jump := test.runJumpiZero lenS cd st (allowed := rt.Allowed sent)
    exact Spends.before jump
      (sim.progress (timeout_mono (maxL _ _) timeout) ref (part.holds hold) (part.range (outer.step range jump))
        left (Block.hits (w := w) (l := l) (r := r) hits).1 supply (fun no => (no l.closedFall).elim))
  · intro cd st e run mark ref hold range t code pc stop placed hits supply _
    obtain ⟨_,_,_,_,_,test,left,_⟩ := Block.paths placed
    have jump := test.runJumpiZero lenS cd st (allowed := rt.Allowed sent)
    exact AtForbidden.before jump
      (sim.trap run mark ref (part.holds hold) (part.range (outer.step range jump))
        left (Block.hits (w := w) (l := l) (r := r) hits).1 supply (fun no => (no l.closedFall).elim))

theorem Implements.right (sim : Implements rt ex F r s sent f u j watch child)
    (part : outer.Part child) (lenS : s.length = n) (w : Fin 32) :
    Implements rt ex F (Block.branch w l r) (1 :: s) sent f u (maxNat i j) watch outer := by
  refine ⟨?_,?_,?_⟩
  · intro cd out st data path ref ok hold range t code pc stop placed hits supply adj
    obtain ⟨_,_,_,hit,mark,test,_,right⟩ := Block.paths placed
    have jump := test.runJumpiNonzero lenS hit (x := 1) (by decide) cd st (allowed := rt.Allowed sent)
    obtain ⟨dst,ch,kept,finish⟩ := sim.run path ref ok (part.holds hold)
      (part.range (outer.step range jump)) right (Block.hits (w := w) (l := l) (r := r) hits).2 supply adj
    exact ⟨dst,ch,part.keeps kept, Finishes.prepend jump
      ((Finishes.prepend (runDest mark (lenS.symm ▸ right.entry) cd st) finish).weaken worstRight)⟩
  · intro cd st k timeout ref hold range t code pc stop placed hits supply adj
    obtain ⟨_,_,_,hit,mark,test,_,right⟩ := Block.paths placed
    have jump := test.runJumpiNonzero lenS hit (x := 1) (by decide) cd st (allowed := rt.Allowed sent)
    exact Spends.before (jump.trans (runDest mark (lenS.symm ▸ right.entry) cd st))
      (sim.progress (timeout_mono (maxR _ _) timeout) ref (part.holds hold) (part.range (outer.step range jump))
        right (Block.hits (w := w) (l := l) (r := r) hits).2 supply adj)
  · intro cd st e run caught ref hold range t code pc stop placed hits supply adj
    obtain ⟨_,_,_,hit,mark,test,_,right⟩ := Block.paths placed
    have jump := test.runJumpiNonzero lenS hit (x := 1) (by decide) cd st (allowed := rt.Allowed sent)
    exact AtForbidden.before (jump.trans (runDest mark (lenS.symm ▸ right.entry) cd st))
      (sim.trap run caught ref (part.holds hold) (part.range (outer.step range jump))
        right (Block.hits (w := w) (l := l) (r := r) hits).2 supply adj)
end

def choice (path : Trail) {l : Consumer L A Γ Y} {r : Consumer L B Γ₁ Z}
    (u : Cover Y Z X) (w : Fin 32)
    (x : TakenIn rt ops ex (u.thinLeft.comp ι) l watch false) (c : Cover Γ Γ₁ Θ) (y : TakenIn rt ops ex (u.thinRight.comp ι) r watch ad) :
    Checked (TakenIn rt ops ex ι (.caseSum l c u r) watch ad) := do
  let a ← checked (.caseLeft :: path) .stackReach (arm x c.thinLeft _ (maxL _ (width B)))
  let b ← checked (.caseRight :: path) .stackReach (arm y c.thinRight _ (maxR (width A) _))
  return ⟨Block.branch w a.block b.block, by
    intro F hf ρ v sent Q tot ver
    cases ver with
    | inl sub =>
      rename_i val
      rw [← c.selectLeft] at sub
      have sim := @a.sound F hf ρ _ sent Q tot sub
      rw [c.selectLeft] at sim
      have lenS := armLength val (heightLen hf ρ) (maxL _ (width B))
      dsimp only [enc,Sum.elim,List.cons_append]
      rw [cat]
      exact sim.left (.id _) lenS w
    | inr sub =>
      rename_i val
      rw [← c.selectRight] at sub
      have sim := @b.sound F hf ρ _ sent Q tot sub
      rw [c.selectRight] at sim
      have lenS := armLength val (heightLen hf ρ) (maxR (width A) _)
      dsimp only [enc,Sum.elim,List.cons_append]
      rw [cat]
      exact sim.right (.id _) lenS w⟩

end Sonatina.Typed.Lower
