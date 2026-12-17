import Backend.Evm.Lower.Transfer
import Backend.Evm.Lower.Operands

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}
variable {ex : Exits h D}

def receive {d : Command L D (A :: Γ)} (x : Lowered rt ops ex d) :
    Taken rt ops ex (.muTilde d) :=
  ⟨x.block, by
    intro F hf ρ a sent Q v
    cases v with
    | muTilde sub =>
      have sim := @x.sound F hf (a,ρ) sent Q sub
      dsimp only [stack] at sim
      rw [cat] at sim
      exact @sim⟩

def unpack {d : Command L D (A :: B :: Γ)} (x : Lowered rt ops ex d) :
    Taken rt ops ex (.split d) := by
  have e : height h (A :: B :: Γ) = height h Γ + width (.tensor A B) := by
    change height h Γ + width B + width A = height h Γ + (width A + width B)
    rw [Nat.add_assoc, Nat.add_comm (width B)]
  let shift {n m : Nat} (eq : n = m) (x : Block n) : Block m := eq ▸ x
  have law : ∀ {n m : Nat} (eq : n = m) (b : Block n) {s sent}
      {F : List Nat} {f : Relational.Comp R E (ExitVal V D)},
      Implements rt ex F b s sent f → Implements rt ex F (shift eq b) s sent f := by
    intro n m eq; cases eq; intro b s sent F f v; exact @v
  refine ⟨shift e x.block, ?_⟩
  intro F hf ρ a sent Q v
  cases v with
  | split sub =>
    refine law e _ ?_
    have sim := @x.sound F hf (a.1,a.2,ρ) sent Q sub
    dsimp only [stack] at sim
    rw [cat,cat] at sim
    change Implements _ _ _ _ ((enc A a.1 ++ enc B a.2) ++ _) _ _
    rw [cat]
    exact @sim

def discard {d : Command L D Γ} (x : Lowered rt ops ex d) :
    Option (Taken rt ops ex (.drop (A := A) d)) := do
  let pop ← release (height h Γ) 0 (width A)
  return ⟨x.block.before pop.code pop.gas, by
    intro F hf ρ a sent Q v
    cases v with
    | drop sub =>
      exact Implements.prepend (x.sound hf ρ sub)
        (fun cd => pop.sound cd (s := []) rfl (encLength _ _) (heightLen hf ρ))⟩

abbrev Arm (rt : Runtime L R E) (ops : PureOp L V) (ex : Exits h D)
    (k : Consumer L A D Γ) (i : Thin Γ Θ) (n : Nat) :=
  Chunk (height h Θ + n) fun x =>
    ∀ {F : List Nat}, F.length = h → ∀ (ρ : Env V Θ) (a : Val V A) {sent}
      {Q : Relational.Out R E (ExitVal V D) → Type q},
      Consumer.Verify ops rt.spec Q k (i.select ρ) a sent →
      Implements rt ex F x (zeros (n - width A) ++ (enc A a ++ (stack ρ ++ F))) sent
        (k.eval (ElgotModel.rel rt.machine ops) (i.select ρ) a)

/-- Project the case support once, after removing only the padding of
this arm. Shared captures remain beneath the argument in either branch. -/
def arm {k : Consumer L A D Γ} (x : Taken rt ops ex k)
    (i : Thin Γ Θ) (n : Nat) (fits : width A ≤ n) : Option (Arm rt ops ex k i n) := do
  let project ← trimCtx i h (width A)
  let pop ← release (height h Θ + width A) 0 (n - width A)
  have e : height h Θ + width A + (n - width A) + 0 = height h Θ + n := by
    rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm (width A), diffAdd fits]
  let f := cast (congr (congrArg Closed e) (Eq.refl _)) pop.code
  return ⟨(x.block.before project.code project.gas).before f pop.gas, by
    intro F hf ρ a sent Q v
    refine Implements.prepend (Implements.prepend (x.sound hf _ a v)
      (fun cd => project.sound cd hf (encLength A a) ρ)) ?_
    intro cd
    exact Runs.reindex (pop.sound cd (s := []) rfl (zlen _)
      (pushed (encLength A a) (heightLen hf ρ))) e rfl⟩

def choice {l : Consumer L A D Γ} {r : Consumer L B D Δ} (w : Fin 32)
    (x : Taken rt ops ex l) (c : Cover Γ Δ Θ) (y : Taken rt ops ex r) :
    Option (Taken rt ops ex (.caseSum l c r)) := do
  let a ← arm x c.thinLeft _ (maxL _ (width B))
  let b ← arm y c.thinRight _ (maxR (width A) _)
  let u ← unite a.block.live b.block.live
  if eq : a.block.falls = none then
    return ⟨Block.branch w a.block b.block eq u, by
      intro F hf ρ v sent Q ver
      cases ver with
      | inl sub =>
        rw [← c.selectLeft] at sub
        have sim := @a.sound F hf ρ _ sent Q sub
        rw [c.selectLeft] at sim
        intro cd out st data path ref ok
        obtain ⟨dst,ch,done⟩ := sim path ref ok
        refine ⟨dst,ch,fun t => ?_⟩
        dsimp only [enc,Sum.elim,List.cons_append]
        rw [cat]
        refine Block.Valid.left (done t) ?_ w eq u
        rw [len,zlen,len,encLength,heightLen hf,Nat.add_comm (width A),Nat.add_comm,
          Nat.add_assoc,Nat.add_comm (width A),diffAdd (maxL _ _)]
      | inr sub =>
        rw [← c.selectRight] at sub
        have sim := @b.sound F hf ρ _ sent Q sub
        rw [c.selectRight] at sim
        intro cd out st data path ref ok
        obtain ⟨dst,ch,done⟩ := sim path ref ok
        refine ⟨dst,ch,fun t => ?_⟩
        dsimp only [enc,Sum.elim,List.cons_append]
        rw [cat]
        refine Block.Valid.right (done t) ?_ w eq u
        rw [len,zlen,len,encLength,heightLen hf,Nat.add_comm (width B),Nat.add_comm,
          Nat.add_assoc,Nat.add_comm (width B),diffAdd (maxR _ _)]⟩
  else none

end Sonatina.Typed.Lower
