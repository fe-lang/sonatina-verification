import Prelude
import Sonatina.ScheduleCongruence
import Sonatina.EvmSeparation
import Sonatina.Checks.M1

/-!
# Schedule Congruence Checks

Symbolic `.refl` checks and zero-axiom guards for `Sonatina.ScheduleCongruence`:
1. General topological-schedule independence (`schedulesEqv`) on the `M1.abcRegion` shape
   (`A → B` with independent effectful `C`: schedules `ABC = [0, 1, 2]`, `ACB = [0, 2, 1]`,
   and `CAB = [2, 0, 1]`), checked symbolically on arbitrary `x y v : Nat` over a partial state
   owning only `slot0`.
2. EVM disjoint-slot schedule independence via `schedulesEqv` (`twoStoreRegion`: `[0, 1]` vs
   `[1, 0]`) and direct interoperability with `Prelude.Container.Free.Congruence.Commute.bind`.
3. Dynamic-tier `Heap.machine` write-write commutation (`heapStoreStoreCommute`) checked
   symbolically on arbitrary heap contents.
4. Zero-axiom `#print axioms` guards covering all public declarations of
   `Sonatina.ScheduleCongruence`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.ScheduleCongruence

open Prelude Prelude.Container Sonatina.ListNat Sonatina.Checks.M1
open scoped Prelude

private theorem mem_singleton_eq {α : Type} {a b : α} : a ∈ [b] → a = b
  | .head _ => rfl
  | .tail _ h => nomatch h

/-! ### 1. General `schedulesEqv` on `M1.abcRegion` (`ABC`, `ACB`, `CAB`) -/

private def m1Slot0 : List SlotEff := [.slot0]

private theorem m1WritesWithin : M1.opSem.WritesWithin := by
  intro o args fp outs fp' he e hmem
  cases o with
  | add =>
      cases args with
      | nil => cases he
      | cons a rest =>
        cases a with
        | mk ta va =>
          cases ta
          cases rest with
          | nil => cases he
          | cons b rest' =>
            cases b with
            | mk tb vb =>
              cases tb
              cases rest' with
              | nil =>
                cases fp with
                | nil =>
                  cases he
                  cases hmem
                | cons _ _ => cases he
              | cons _ _ => cases he
  | mul =>
      cases args with
      | nil => cases he
      | cons a rest =>
        cases a with
        | mk ta va =>
          cases ta
          cases rest with
          | nil => cases he
          | cons b rest' =>
            cases b with
            | mk tb vb =>
              cases tb
              cases rest' with
              | nil =>
                cases fp with
                | nil =>
                  cases he
                  cases hmem
                | cons _ _ => cases he
              | cons _ _ => cases he
  | load slot =>
      cases args with
      | nil =>
        cases fp with
        | nil => cases he
        | cons x rest =>
          cases x with
          | mk s' v =>
            cases rest with
            | nil =>
              unfold M1.opSem at he
              dsimp only at he
              by_cases hs : s' = slot
              · rw [if_pos hs] at he
                cases he
                cases hmem with
                | head => exact List.Mem.head _
                | tail _ h' => cases h'
              · rw [if_neg hs] at he
                cases he
            | cons _ _ => cases he
      | cons _ _ => cases he
  | store slot =>
      cases args with
      | nil => cases he
      | cons a rest =>
        cases a with
        | mk ta va =>
          cases ta
          cases rest with
          | nil =>
            cases fp with
            | nil => cases he
            | cons x rest' =>
              cases x with
              | mk s' v =>
                cases rest' with
                | nil =>
                  unfold M1.opSem at he
                  dsimp only at he
                  by_cases hs : s' = slot
                  · rw [if_pos hs] at he
                    cases he
                    cases hmem with
                    | head => exact List.Mem.head _
                    | tail _ h' => cases h'
                  · rw [if_neg hs] at he
                    cases he
                | cons _ _ => cases he
          | cons _ _ => cases he

private theorem m1OutTyped : M1.opSem.PartialOutTyped (OwnsTokens m1Slot0) := by
  intro o args p outs p' _ _ hstep
  dsimp only [OpSem.partialMachine, OpSem.stepPartial] at hstep
  cases o with
  | add =>
      cases args with
      | nil => cases hstep
      | cons a rest =>
        cases a with
        | mk ta va =>
          cases ta
          cases rest with
          | nil => cases hstep
          | cons b rest' =>
            cases b with
            | mk tb vb =>
              cases tb
              cases rest' with
              | nil =>
                cases hstep
                exact ⟨rfl, trivial⟩
              | cons _ _ => cases hstep
  | mul =>
      cases args with
      | nil => cases hstep
      | cons a rest =>
        cases a with
        | mk ta va =>
          cases ta
          cases rest with
          | nil => cases hstep
          | cons b rest' =>
            cases b with
            | mk tb vb =>
              cases tb
              cases rest' with
              | nil =>
                cases hstep
                exact ⟨rfl, trivial⟩
              | cons _ _ => cases hstep
  | load slot =>
      cases args with
      | nil =>
        dsimp only [M1.sig, PMap.readList, PMap.readStep, OpSem.afterRead] at hstep
        cases hcell : p slot with
        | none =>
          rw [hcell] at hstep
          cases hstep
        | some v =>
          rw [hcell] at hstep
          dsimp only [OpSem.outcome, M1.opSem] at hstep
          rw [if_pos rfl] at hstep
          cases hstep
          exact ⟨rfl, trivial⟩
      | cons _ _ =>
        dsimp only [M1.sig, PMap.readList, PMap.readStep, OpSem.afterRead] at hstep
        cases hcell : p slot with
        | none =>
          rw [hcell] at hstep
          cases hstep
        | some _ =>
          rw [hcell] at hstep
          cases hstep
  | store slot =>
      dsimp only [M1.sig, PMap.readList, PMap.readStep, OpSem.afterRead] at hstep
      cases args with
      | nil =>
        cases hcell : p slot with
        | none => rw [hcell] at hstep; cases hstep
        | some _ => rw [hcell] at hstep; cases hstep
      | cons a rest =>
        cases a with
        | mk ta va =>
          cases ta
          cases rest with
          | nil =>
            cases hcell : p slot with
            | none => rw [hcell] at hstep; cases hstep
            | some v =>
              rw [hcell] at hstep
              dsimp only [OpSem.outcome, M1.opSem] at hstep
              rw [if_pos rfl] at hstep
              cases hstep
              exact trivial
          | cons _ _ =>
            cases hcell : p slot with
            | none => rw [hcell] at hstep; cases hstep
            | some _ => rw [hcell] at hstep; cases hstep

private def m1AbcNoFault : M1.opSem.RegionNoFault M1.abcRegion (OwnsTokens m1Slot0) := by
  intro u o vs es hnd args htArgs p hp hf
  match u with
  | 0 =>
      cases hnd
      match args, htArgs with
      | [⟨(), a⟩, ⟨(), b⟩], _ => exact Identity.inrNotInl hf
      | [], h => exact False.elim h
      | [_], ⟨_, h⟩ => exact False.elim h
      | _ :: _ :: _ :: _, ⟨_, _, h⟩ => exact False.elim h
  | 1 =>
      cases hnd
      match args, htArgs with
      | [⟨(), a⟩, ⟨(), b⟩], _ => exact Identity.inrNotInl hf
      | [], h => exact False.elim h
      | [_], ⟨_, h⟩ => exact False.elim h
      | _ :: _ :: _ :: _, ⟨_, _, h⟩ => exact False.elim h
  | 2 =>
      cases hnd
      match args, htArgs with
      | [], _ =>
          let step : (c : Option Nat) → p .slot0 ≡ c →
              ((OpSem.afterRead M1.opSem (.load .slot0) [] p
                (PMap.readStep .slot0 c (some []))).toSum ≡ .inl .fault) → Empty
            | none, hc, _ => hp .slot0 (List.Mem.head _) hc
            | some _, _, h => Identity.inrNotInl h
          exact step (p .slot0) Identity.refl hf
      | _ :: _, h => exact False.elim h
  | _ + 3 => cases hnd

private theorem abcRegionTyped : OpRegionTyped M1.abcRegion where
  opOnly u hu := by
    match u with
    | 0 => exact ⟨.add, [.arg 0, .arg 1], [], rfl⟩
    | 1 => exact ⟨.mul, [.res 0 0, .arg 1], [], rfl⟩
    | 2 => exact ⟨.load .slot0, [], [(.slot0, .entry .slot0)], rfl⟩
    | n + 3 =>
      exact False.elim (Nat.not_le_of_gt hu (Nat.le_add_left 3 n))
  valInputTyped u o vs es hnd := by
    match u with
    | 0 =>
      cases hnd
      refine ⟨rfl, ?_⟩
      intro k ref ty href hty
      match k with
      | 0 => cases href; cases hty; rfl
      | 1 => cases href; cases hty; rfl
      | _ + 2 => cases href
    | 1 =>
      cases hnd
      refine ⟨rfl, ?_⟩
      intro k ref ty href hty
      match k with
      | 0 => cases href; cases hty; exact ⟨.add, [.arg 0, .arg 1], [], rfl, rfl⟩
      | 1 => cases href; cases hty; rfl
      | _ + 2 => cases href
    | 2 =>
      cases hnd
      refine ⟨rfl, ?_⟩
      intro k ref ty href _
      cases k <;> cases href
    | _ + 3 => cases hnd

private theorem abcLinearEff : LinearEff M1.abcRegion := by
  intro u v o₁ vs₁ es₁ o₂ vs₂ es₂ e hne hu hv he₁ he₂
  match u with
  | 0 => cases hu; cases he₁
  | 1 => cases hu; cases he₁
  | 2 =>
    match v with
    | 0 => cases hv; cases he₂
    | 1 => cases hv; cases he₂
    | 2 => exact (hne rfl).elim
    | _ + 3 => cases hv
  | _ + 3 => cases hu

private theorem nodup_triple {α : Type} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : [x, y, z].Nodup :=
  List.Pairwise.cons
    (fun _ ha => match ha with
      | .head _ => hxy
      | .tail _ (.head _) => hxz
      | .tail _ (.tail _ h) => nomatch h)
    (List.Pairwise.cons
      (fun _ ha => match ha with
        | .head _ => hyz
        | .tail _ h => nomatch h)
      (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil))

private theorem mem_triple_elim {α : Type} {P : α → Prop} {x y z u : α}
    (hx : P x) (hy : P y) (hz : P z) (h : u ∈ [x, y, z]) : P u :=
  match h with
  | .head _ => hx
  | .tail _ (.head _) => hy
  | .tail _ (.tail _ (.head _)) => hz
  | .tail _ (.tail _ (.tail _ h')) => nomatch h'

private theorem nodup_012 : ([0, 1, 2] : List NodeId).Nodup :=
  nodup_triple (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h)
    (fun h => Nat.noConfusion (Nat.succ.inj h))

private theorem nodup_021 : ([0, 2, 1] : List NodeId).Nodup :=
  nodup_triple (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h)
    (fun h => Nat.noConfusion (Nat.succ.inj h))

private theorem nodup_201 : ([2, 0, 1] : List NodeId).Nodup :=
  nodup_triple (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion (Nat.succ.inj h))
    (fun h => Nat.noConfusion h)

private theorem mem_arg0_arg1_ne_res {w p : Nat}
    (h : ValRef.res w p ∈ [ValRef.arg 0, ValRef.arg 1]) : False := by
  cases h with
  | tail _ h1 => cases h1 with | tail _ h2 => cases h2

private theorem mem_res0_arg1_eq {w p : Nat}
    (h : ValRef.res w p ∈ [ValRef.res 0 0, ValRef.arg 1]) : w = 0 := by
  cases h with
  | head => rfl
  | tail _ h1 => cases h1 with | tail _ h2 => cases h2

private theorem abcValid012 : ValidOpSuffix M1.abcRegion [] [0, 1, 2] where
  nodup := nodup_012
  inBounds _ hu := mem_triple_elim (P := fun k => k < 3)
    (Nat.succ_le_succ (Nat.zero_le 2))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
    (Nat.le_refl 3) hu
  disjDone _ _ h := nomatch h
  valDep u o vs es _ hnd w p hp := by
    match u with
    | 0 =>
      cases hnd
      exact (mem_arg0_arg1_ne_res hp).elim
    | 1 =>
      cases hnd
      have hw : w = 0 := mem_res0_arg1_eq hp
      subst hw
      exact .inr (.head (List.Mem.head _))
    | 2 => cases hnd; cases hp
    | _ + 3 => cases hnd

private theorem abcValid021 : ValidOpSuffix M1.abcRegion [] [0, 2, 1] where
  nodup := nodup_021
  inBounds _ hu := mem_triple_elim (P := fun k => k < 3)
    (Nat.succ_le_succ (Nat.zero_le 2))
    (Nat.le_refl 3)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) hu
  disjDone _ _ h := nomatch h
  valDep u o vs es _ hnd w p hp := by
    match u with
    | 0 =>
      cases hnd
      exact (mem_arg0_arg1_ne_res hp).elim
    | 1 =>
      cases hnd
      have hw : w = 0 := mem_res0_arg1_eq hp
      subst hw
      exact .inr (.head (List.Mem.tail _ (List.Mem.head _)))
    | 2 => cases hnd; cases hp
    | _ + 3 => cases hnd

private theorem abcValid201 : ValidOpSuffix M1.abcRegion [] [2, 0, 1] where
  nodup := nodup_201
  inBounds _ hu := mem_triple_elim (P := fun k => k < 3)
    (Nat.le_refl 3)
    (Nat.succ_le_succ (Nat.zero_le 2))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) hu
  disjDone _ _ h := nomatch h
  valDep u o vs es _ hnd w p hp := by
    match u with
    | 0 =>
      cases hnd
      exact (mem_arg0_arg1_ne_res hp).elim
    | 1 =>
      cases hnd
      have hw : w = 0 := mem_res0_arg1_eq hp
      subst hw
      exact .inr (.tail (.head (List.Mem.head _)))
    | 2 => cases hnd; cases hp
    | _ + 3 => cases hnd

private theorem abcDirectDep_iff {w u : NodeId} (h : DirectDep M1.abcRegion w u) :
    w = 0 ∧ u = 1 := by
  rcases h with ⟨o, vs, es, hnd, hdep⟩
  match u with
  | 0 =>
    cases hnd
    cases hdep with
    | inl hv =>
      rcases hv with ⟨p, hp⟩
      cases hp with | tail _ h1 => cases h1 with | tail _ h2 => cases h2
    | inr he => rcases he with ⟨e, he⟩; cases he
  | 1 =>
    cases hnd
    cases hdep with
    | inl hv =>
      rcases hv with ⟨p, hp⟩
      cases hp with
      | head => exact ⟨rfl, rfl⟩
      | tail _ h1 => cases h1 with | tail _ h2 => cases h2
    | inr he => rcases he with ⟨e, he⟩; cases he
  | 2 =>
    cases hnd
    cases hdep with
    | inl hv => rcases hv with ⟨p, hp⟩; cases hp
    | inr he =>
      rcases he with ⟨e, he⟩
      cases he with
      | tail _ h1 => cases h1
  | _ + 3 => cases hnd

private theorem abcDep012 : RespectsDeps M1.abcRegion [0, 1, 2] := by
  intro w u _ hdep
  rcases abcDirectDep_iff hdep with ⟨rfl, rfl⟩
  exact .head (List.Mem.head _)

private theorem abcDep021 : RespectsDeps M1.abcRegion [0, 2, 1] := by
  intro w u _ hdep
  rcases abcDirectDep_iff hdep with ⟨rfl, rfl⟩
  exact .head (List.Mem.tail _ (List.Mem.head _))

private theorem abcDep201 : RespectsDeps M1.abcRegion [2, 0, 1] := by
  intro w u _ hdep
  rcases abcDirectDep_iff hdep with ⟨rfl, rfl⟩
  exact .tail (.head (List.Mem.head _))

private theorem perm_012_021 : ∀ x, x ∈ ([0, 1, 2] : List NodeId) ↔ x ∈ ([0, 2, 1] : List NodeId) := by
  intro x; constructor <;> intro hx
  · cases hx with
    | head => exact List.Mem.head _
    | tail _ h1 =>
      cases h1 with
      | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ h2 =>
        cases h2 with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h3 => cases h3
  · cases hx with
    | head => exact List.Mem.head _
    | tail _ h1 =>
      cases h1 with
      | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ h2 =>
        cases h2 with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h3 => cases h3

private theorem perm_012_201 : ∀ x, x ∈ ([0, 1, 2] : List NodeId) ↔ x ∈ ([2, 0, 1] : List NodeId) := by
  intro x; constructor <;> intro hx
  · cases hx with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ h1 =>
      cases h1 with
      | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | tail _ h2 =>
        cases h2 with
        | head => exact List.Mem.head _
        | tail _ h3 => cases h3
  · cases hx with
    | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | tail _ h1 =>
      cases h1 with
      | head => exact List.Mem.head _
      | tail _ h2 =>
        cases h2 with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ h3 => cases h3

private theorem perm_021_201 : ∀ x, x ∈ ([0, 2, 1] : List NodeId) ↔ x ∈ ([2, 0, 1] : List NodeId) :=
  fun x => ⟨fun h => (perm_012_201 x).mp ((perm_012_021 x).mpr h),
            fun h => (perm_012_021 x).mp ((perm_012_201 x).mpr h)⟩

/-- `ABC = [0, 1, 2]` and `ACB = [0, 2, 1]` on `M1.abcRegion` via `schedulesEqv`. -/
def abcVsAcb (x y : Nat) :
    (eqvCongruenceOn M1.opSem.partialMachine (ownsTokensPreserved M1.opSem m1Slot0)).Rel
      (evalToValsFree M1.asBoolNone M1.abcRegion M1.abcRegion.outVals [0, 1, 2]
        (Region.Env.ofArgs [M1.mkNat x, M1.mkNat y]))
      (evalToValsFree M1.asBoolNone M1.abcRegion M1.abcRegion.outVals [0, 2, 1]
        (Region.Env.ofArgs [M1.mkNat x, M1.mkNat y])) :=
  schedulesEqv M1.opSem m1WritesWithin M1.asBoolNone
    (ownsTokensPreserved M1.opSem m1Slot0) m1OutTyped m1AbcNoFault
    abcRegionTyped abcLinearEff abcValid012 abcValid021 abcDep012 abcDep021 perm_012_021
    ⟨rfl, rfl, trivial⟩

/-- `ABC = [0, 1, 2]` and `CAB = [2, 0, 1]` on `M1.abcRegion` via `schedulesEqv`. -/
def abcVsCab (x y : Nat) :
    (eqvCongruenceOn M1.opSem.partialMachine (ownsTokensPreserved M1.opSem m1Slot0)).Rel
      (evalToValsFree M1.asBoolNone M1.abcRegion M1.abcRegion.outVals [0, 1, 2]
        (Region.Env.ofArgs [M1.mkNat x, M1.mkNat y]))
      (evalToValsFree M1.asBoolNone M1.abcRegion M1.abcRegion.outVals [2, 0, 1]
        (Region.Env.ofArgs [M1.mkNat x, M1.mkNat y])) :=
  schedulesEqv M1.opSem m1WritesWithin M1.asBoolNone
    (ownsTokensPreserved M1.opSem m1Slot0) m1OutTyped m1AbcNoFault
    abcRegionTyped abcLinearEff abcValid012 abcValid201 abcDep012 abcDep201 perm_012_201
    ⟨rfl, rfl, trivial⟩

/-- `ACB = [0, 2, 1]` and `CAB = [2, 0, 1]` on `M1.abcRegion` via `schedulesEqv`. -/
def acbVsCab (x y : Nat) :
    (eqvCongruenceOn M1.opSem.partialMachine (ownsTokensPreserved M1.opSem m1Slot0)).Rel
      (evalToValsFree M1.asBoolNone M1.abcRegion M1.abcRegion.outVals [0, 2, 1]
        (Region.Env.ofArgs [M1.mkNat x, M1.mkNat y]))
      (evalToValsFree M1.asBoolNone M1.abcRegion M1.abcRegion.outVals [2, 0, 1]
        (Region.Env.ofArgs [M1.mkNat x, M1.mkNat y])) :=
  schedulesEqv M1.opSem m1WritesWithin M1.asBoolNone
    (ownsTokensPreserved M1.opSem m1Slot0) m1OutTyped m1AbcNoFault
    abcRegionTyped abcLinearEff abcValid021 abcValid201 abcDep021 abcDep201 perm_021_201
    ⟨rfl, rfl, trivial⟩

/-- Partial state owning only `slot0 := v` (unowned `slot1 := none`). -/
def stateSlot0 (v : Nat) : PState M1.Part
  | .slot0 => some v
  | .slot1 => none

def ownsSlot0 (v : Nat) : OwnsTokens m1Slot0 (stateSlot0 v) := fun e he h =>
  False.elim (by
    have hEq := h.toEq
    cases he with
    | head => cases hEq
    | tail _ h' => cases h')

set_option smartUnfolding false in
example (x y v : Nat) :
    (abcVsAcb x y (stateSlot0 v) (ownsSlot0 v)).1 ≡
      (Identity.refl : some [M1.mkNat ((x + y) * y), M1.mkNat v] ≡
        some [M1.mkNat ((x + y) * y), M1.mkNat v]) := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (abcVsAcb x y (stateSlot0 v) (ownsSlot0 v)).2 .slot0 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (abcVsAcb x y (stateSlot0 v) (ownsSlot0 v)).2 .slot1 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (abcVsCab x y (stateSlot0 v) (ownsSlot0 v)).1 ≡
      (Identity.refl : some [M1.mkNat ((x + y) * y), M1.mkNat v] ≡
        some [M1.mkNat ((x + y) * y), M1.mkNat v]) := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (abcVsCab x y (stateSlot0 v) (ownsSlot0 v)).2 .slot0 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (abcVsCab x y (stateSlot0 v) (ownsSlot0 v)).2 .slot1 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (acbVsCab x y (stateSlot0 v) (ownsSlot0 v)).1 ≡
      (Identity.refl : some [M1.mkNat ((x + y) * y), M1.mkNat v] ≡
        some [M1.mkNat ((x + y) * y), M1.mkNat v]) := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (acbVsCab x y (stateSlot0 v) (ownsSlot0 v)).2 .slot0 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (x y v : Nat) :
    (acbVsCab x y (stateSlot0 v) (ownsSlot0 v)).2 .slot1 ≡ Identity.refl := Identity.refl

/-! ### 2. EVM disjoint-slot schedule independence and `Commute.bind` interop -/

def evmSlots12 : List EvmEff := [.slot 1, .slot 2]

def evmSstoreNoFault (cv k v : Nat) (hk : EvmEff.slot k ∈ evmSlots12)
    (p : PState EvmPart) (hp : OwnsTokens evmSlots12 p) :
    Refute ((evmOpSem cv).partialMachine ((.sstore k, [word v]), p) ≡ .inl .fault) :=
  let step : (c : Option Nat) → p (.slot k) ≡ c →
      ((OpSem.afterRead (evmOpSem cv) (.sstore k) [word v] p
        (PMap.readStep (.slot k) c (some []))).toSum ≡ .inl .fault) → Empty
    | none, h, _ => hp (.slot k) hk h
    | some _, _, hf => Identity.inrNotInl hf
  step (p (.slot k)) Identity.refl

theorem slot12Disj : evmSig.DisjointEff (.sstore 1) (.sstore 2) :=
  fun _ h₁ h₂ =>
    nomatch Nat.succ.inj (EvmEff.slot.inj ((mem_singleton_eq h₁).symm.trans (mem_singleton_eq h₂)))

def evmSstore12Comm (cv x y : Nat) :
    (eqvCongruenceOn (α := Option (List (Tagged EvmVal)))
      (evmOpSem cv).partialMachine (ownsTokensPreserved (evmOpSem cv) evmSlots12)).Commute
      (.sstore 1, [word x]) (.sstore 2, [word y]) :=
  partialCommute (evmOpSem cv) (evmWritesWithin cv)
    (ownsTokensPreserved (evmOpSem cv) evmSlots12)
    slot12Disj
    (evmSstoreNoFault cv 1 x (List.Mem.head _))
    (evmSstoreNoFault cv 2 y (List.Mem.tail _ (List.Mem.head _)))

/-- A 2-node EVM RVSDG region storing `arg 0` to slot 1 and `arg 1` to slot 2, returning `arg 0`. -/
def twoStoreRegion : Region evmSig :=
  .mk [.word, .word] [.slot 1, .slot 2]
    [ .op (.sstore 1) [.arg 0] [(.slot 1, .entry (.slot 1))]
    , .op (.sstore 2) [.arg 1] [(.slot 2, .entry (.slot 2))] ]
    [.arg 0]
    [(.slot 1, .after 0 (.slot 1)), (.slot 2, .after 1 (.slot 2))]

def twoStoreSchedulesEqv (cv x y : Nat) :
    (eqvCongruenceOn (evmOpSem cv).partialMachine
      (ownsTokensPreserved (evmOpSem cv) evmSlots12)).Rel
      (evalToValsFree evmAsBool twoStoreRegion twoStoreRegion.outVals [0, 1]
        (Region.Env.ofArgs [word x, word y]))
      (evalToValsFree evmAsBool twoStoreRegion twoStoreRegion.outVals [1, 0]
        (Region.Env.ofArgs [word x, word y])) :=
  evalToValsFreeSwapOp (evmOpSem cv) (evmWritesWithin cv) evmAsBool
    (ownsTokensPreserved (evmOpSem cv) evmSlots12)
    twoStoreRegion twoStoreRegion.outVals
    (fun (h : (0 : Nat) ≡ 1) => nomatch h.toEq) Identity.refl Identity.refl
    (fun p (h : ValRef.res 1 p ∈ [ValRef.arg 0]) => match h with | .tail _ h' => nomatch h')
    (fun p (h : ValRef.res 0 p ∈ [ValRef.arg 1]) => match h with | .tail _ h' => nomatch h')
    slot12Disj
    (Region.Env.ofArgs [word x, word y]) Identity.refl Identity.refl
    (evmSstoreNoFault cv 1 x (List.Mem.head _))
    (evmSstoreNoFault cv 2 y (List.Mem.tail _ (List.Mem.head _)))
    []

def state12 (v₁ v₂ : Nat) : PState EvmPart
  | .slot 1 => some v₁
  | .slot 2 => some v₂
  | .slot _ => none
  | .array _ _ => none
  | .exit => none

def owns12 (v₁ v₂ : Nat) : OwnsTokens evmSlots12 (state12 v₁ v₂) := fun e he h =>
  False.elim (by
    have hEq := h.toEq
    cases he with
    | head => cases hEq
    | tail _ he' =>
      cases he' with
      | head => cases hEq
      | tail _ h' => cases h')

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (twoStoreSchedulesEqv cv x y (state12 v₁ v₂) (owns12 v₁ v₂)).1 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (twoStoreSchedulesEqv cv x y (state12 v₁ v₂) (owns12 v₁ v₂)).2 (.slot 1) ≡ Identity.refl :=
  Identity.refl

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (twoStoreSchedulesEqv cv x y (state12 v₁ v₂) (owns12 v₁ v₂)).2 (.slot 2) ≡ Identity.refl :=
  Identity.refl

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (twoStoreSchedulesEqv cv x y (state12 v₁ v₂) (owns12 v₁ v₂)).2 .exit ≡ Identity.refl :=
  Identity.refl

/-- Interoperability with `Prelude.Container.Free.Congruence.Commute.bind`:
two computations touching disjoint slots commute. -/
def slot1Class (a : (evmSig.container EvmVal).Shape) : Type :=
  (x : Nat) × (a ≡ (.sstore 1, [word x]))

def slot2Class (a : (evmSig.container EvmVal).Shape) : Type :=
  (y : Nat) × (a ≡ (.sstore 2, [word y]))

def prog1 (x : Nat) : Free (evmSig.container EvmVal) (List (Tagged EvmVal)) :=
  .request (.sstore 1, [word x]) .pure

def prog2 (y : Nat) : Free (evmSig.container EvmVal) (List (Tagged EvmVal)) :=
  .request (.sstore 2, [word y]) .pure

def prog12CommBind (cv x y : Nat)
    (k : List (Tagged EvmVal) → List (Tagged EvmVal) →
      Free (evmSig.container EvmVal) (Option (List (Tagged EvmVal)))) :
    (eqvCongruenceOn (evmOpSem cv).partialMachine
      (ownsTokensPreserved (evmOpSem cv) evmSlots12)).Rel
      ((prog1 x).bind fun i => (prog2 y).bind (k i))
      ((prog2 y).bind fun j => (prog1 x).bind fun i => k i j) :=
  let eqv := eqvCongruenceOn (α := Option (List (Tagged EvmVal)))
    (evmOpSem cv).partialMachine (ownsTokensPreserved (evmOpSem cv) evmSlots12)
  Free.Congruence.Commute.bind
    (eqv := eqv) (P := slot1Class) (Q := slot2Class)
    (fun _ b pa qb =>
      Identity.transport
        (fun a' => eqv.Commute a' b) pa.2.symm
        (Identity.transport
          (fun b' => eqv.Commute (.sstore 1, [word pa.1]) b') qb.2.symm
          (evmSstore12Comm cv pa.1 qb.1)))
    (FreeDep.request (r := DepPoly.admit slot1Class) (Q := fun _ => PUnit.{1}) ⟨x, Identity.refl⟩
      (fun _ _ => .pure PUnit.unit))
    (FreeDep.request (r := DepPoly.admit slot2Class) (Q := fun _ => PUnit.{1}) ⟨y, Identity.refl⟩
      (fun _ _ => .pure PUnit.unit))
    k

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (prog12CommBind cv x y (fun _ _ => .pure (some [word x]))
      (state12 v₁ v₂) (owns12 v₁ v₂)).1 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (prog12CommBind cv x y (fun _ _ => .pure (some [word x]))
      (state12 v₁ v₂) (owns12 v₁ v₂)).2 (.slot 1) ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (cv v₁ v₂ x y : Nat) :
    (prog12CommBind cv x y (fun _ _ => .pure (some [word x]))
      (state12 v₁ v₂) (owns12 v₁ v₂)).2 (.slot 2) ≡ Identity.refl := Identity.refl

/-! ### 3. Dynamic-tier `Heap.machine` write-write commutation -/

def twoHeap (a b : Nat) : Heap Nat Nat := PMap.set (PMap.single 2 b) 1 a

set_option smartUnfolding false in
example (a b v w : Nat) :
    (heapStoreStoreCommute (V := Nat) 1 2 v w (fun h => nomatch h.toEq)
      (fun _ _ => .pure (42 : Nat)) (twoHeap a b)).1 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (a b v w : Nat) :
    (heapStoreStoreCommute (V := Nat) 1 2 v w (fun h => nomatch h.toEq)
      (fun _ _ => .pure (42 : Nat)) (twoHeap a b)).2 1 ≡ Identity.refl := Identity.refl

set_option smartUnfolding false in
example (a b v w : Nat) :
    (heapStoreStoreCommute (V := Nat) 1 2 v w (fun h => nomatch h.toEq)
      (fun _ _ => .pure (42 : Nat)) (twoHeap a b)).2 2 ≡ Identity.refl := Identity.refl

/-! ### 4. Zero-axiom audit -/

/-- info: 'Sonatina.ResultEqv.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ResultEqv.refl

/-- info: 'Sonatina.ResultEqv.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ResultEqv.symm

/-- info: 'Sonatina.ResultEqv.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ResultEqv.trans

/-- info: 'Sonatina.eqvCongruenceOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.eqvCongruenceOn

/-- info: 'Sonatina.eqvCongruence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.eqvCongruence

/-- info: 'Sonatina.eqvRequestGuarded' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.eqvRequestGuarded

/-- info: 'Sonatina.localCommute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.localCommute

/-- info: 'Sonatina.partialCommute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.partialCommute

/-- info: 'Sonatina.ownsTokensPreserved' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ownsTokensPreserved

/-- info: 'Sonatina.heapStoreStoreCommute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.heapStoreStoreCommute

/-- info: 'Sonatina.evalToValsFree' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evalToValsFree

/-- info: 'Sonatina.evalToValsFreeCongr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evalToValsFreeCongr

/-- info: 'Sonatina.evalToValsFreeSwapOp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evalToValsFreeSwapOp

/-- info: 'Sonatina.splitAtNode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.splitAtNode

/-- info: 'Sonatina.splitAtNodeEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.splitAtNodeEq

/-- info: 'Sonatina.disjointInversions_of_linearEff' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.disjointInversions_of_linearEff

/-- info: 'Sonatina.bubbleOp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.bubbleOp

/-- info: 'Sonatina.schedulesEqvAux' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.schedulesEqvAux

/-- info: 'Sonatina.schedulesEqv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.schedulesEqv

/-- info: 'Sonatina.Checks.M1.opSem' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.M1.opSem

/-- info: 'Sonatina.Checks.ScheduleCongruence.abcVsAcb' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.ScheduleCongruence.abcVsAcb

/-- info: 'Sonatina.Checks.ScheduleCongruence.abcVsCab' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.ScheduleCongruence.abcVsCab

/-- info: 'Sonatina.Checks.ScheduleCongruence.acbVsCab' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.ScheduleCongruence.acbVsCab

/-- info: 'Sonatina.Checks.ScheduleCongruence.twoStoreSchedulesEqv' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.ScheduleCongruence.twoStoreSchedulesEqv

/-- info: 'Sonatina.Checks.ScheduleCongruence.evmSstore12Comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.ScheduleCongruence.evmSstore12Comm

/-- info: 'Sonatina.Checks.ScheduleCongruence.prog12CommBind' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.ScheduleCongruence.prog12CommBind

end Sonatina.Checks.ScheduleCongruence
