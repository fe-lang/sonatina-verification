import Backend.Evm.Typed

/-!
# Execution of placed fragments

A straight-line block transforms its stack in the enclosing program. Every
instance of `Runs` consumes a placement at arbitrary instruction indices and
preserves storage and the empty memory used by pure expressions. The final
return alone allocates memory. Jump rules take the exact destination from
the enclosing block's placement, including the instruction index.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed

abbrev Closed (n m : Nat) := Fragment n (some m) ⟨[], []⟩

/-- A stack transformation with an exact path charge in the machine model. -/
def Runs {n m : Nat} (f : Closed n m) (cd : CallData) (s t : List Nat) (gas : Nat) : Prop :=
  ∀ {code pc stop} (st : Nat → Nat), Placed f code pc stop ⟨⟩ →
    Machine.Reaches cd code ⟨pc, s, [], 0, st⟩ gas ⟨stop, t, [], 0, st⟩

variable {cd : CallData} {code : List Opcode} {pc stop k : Nat}
  {n h m : Nat} {s t u : List Nat} {x y g g' : Nat}

private theorem step {a b : Machine} {o : Opcode}
    (op : nth? code a.pc = some o) (start : a.stack.length ≤ 1024)
    (finish : b.stack.length ≤ 1024) (exec : a.exec cd code o = some (.next b)) :
    Machine.Reaches cd code a (o.gasBound a.activeWords a.stack) b := by
  have ok : a.step cd code = some (.next b) := by
    rw [Machine.step, if_pos start, op, Option.bind_some, exec]
    exact if_pos finish
  have run := Machine.Reaches.step ok (.refl _)
  rw [Machine.gasBound, op] at run
  exact run

theorem Runs.then {f : Closed n h} {q : Closed h m}
    (a : Runs f cd s t g) (b : Runs q cd t u g') :
    Runs (f.before q) cd s u (g + g') := by
  intro _ _ _ st p
  obtain ⟨_, l, r⟩ := p.before
  exact (a st l).trans (b st r)

namespace Runs

/-- Introduce a new pure instruction by its local stack action.
The placement supplies the actual opcode and stack bound in every program. -/
theorem single {f : Closed n m} (o : Opcode) (peak : Nat)
    (op : Single f o peak) (start : s.length ≤ peak) (finish : t.length ≤ peak)
    (exec : ∀ (code : List Opcode) (pc : Nat) (st : Nat → Nat),
      Machine.exec cd code ⟨pc, s, [], 0, st⟩ o = some (.next ⟨pc + 1, t, [], 0, st⟩)) :
    Runs f cd s t (o.gasBound 0 s) := by
  intro code pc stop st p
  obtain ⟨atPc, rfl, limit⟩ := p.op op
  exact step atPc (Nat.le_trans start limit) (Nat.le_trans finish limit) (exec code pc st)

theorem push0 (hs : s.length = h) :
    Runs (.push0 (h := h)) cd s (0 :: s) 2 := by
  subst h
  refine single .push0 (s.length + 1) ?_ (Nat.le_succ _) (Nat.le_refl _) ?_ <;> intros <;> rfl

theorem push (w : Fin 32) (v : Nat) (hs : s.length = h) :
    Runs (.push (h := h) w v) cd s (v % 256 ^ (w.val + 1) :: s) 3 := by
  subst h
  refine single (.push w v) (s.length + 1) ?_ (Nat.le_succ _) (Nat.le_refl _) ?_ <;> intros <;> rfl

theorem add (hs : s.length = h) :
    Runs (.add (h := h)) cd (x :: y :: s) (wrap256 (x + y) :: s) 3 := by
  subst h
  refine single .add (s.length + 2) ?_ (Nat.le_refl _) (Nat.le_succ _) ?_ <;> intros <;> rfl

theorem mul (hs : s.length = h) :
    Runs (.mul (h := h)) cd (x :: y :: s) (wrap256 (x * y) :: s) 5 := by
  subst h
  refine single .mul (s.length + 2) ?_ (Nat.le_refl _) (Nat.le_succ _) ?_ <;> intros <;> rfl

theorem iszero (hs : s.length = h) :
    Runs (.iszero (h := h)) cd (x :: s) ((if wrap256 x = 0 then 1 else 0) :: s) 3 := by
  subst h
  refine single .iszero (s.length + 1) ?_ (Nat.le_refl _) (Nat.le_refl _) ?_ <;> intros <;> rfl

theorem calldataload (hs : s.length = h) :
    Runs (.calldataload (h := h)) cd (x :: s) (wrap256 (cd.word x) :: s) 3 := by
  subst h
  refine single .calldataload (s.length + 1) ?_ (Nat.le_refl _) (Nat.le_refl _) ?_ <;> intros <;> rfl

theorem pop (hs : s.length = h) :
    Runs (.pop (h := h)) cd (x :: s) s 2 := by
  subst h
  refine single .pop (s.length + 1) ?_ (Nat.le_refl _) (Nat.le_succ _) ?_ <;> intros <;> rfl

theorem dup (hs : s.length = h) :
    Runs (.dup (h := h + 1) ⟨0, by decide⟩ (Nat.succ_pos _)) cd
      (x :: s) (x :: x :: s) 3 := by
  subst h
  refine single (.dup ⟨0, by decide⟩) (s.length + 2) ?_
    (Nat.le_succ _) (Nat.le_refl _) ?_ <;> intros <;> rfl

end Runs

variable {a : Nat} {w : Fin 32}

private theorem pushAddress (op : nth? code pc = some (.push w a))
    (fits : a < 256 ^ (w.val + 1)) (hs : s.length + 1 ≤ 1024) (cd : CallData)
    (st : Nat → Nat) :
    Machine.Reaches cd code ⟨pc, s, [], 0, st⟩ 3 ⟨pc + 1, a :: s, [], 0, st⟩ := by
  refine step (o := .push w a) op (Nat.le_of_succ_le hs) hs ?_
  change some (Machine.advance _ (a % 256 ^ (w.val + 1) :: s)) = _
  rw [immediate_exact fits]
  rfl

/-- Transfer to the particular entry justified by the binding. -/
theorem Placed.runJump (p : Placed (.jump (h := h) w) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (hit : jumpTarget code a = some k) (cd : CallData) (st : Nat → Nat) :
    Machine.Reaches cd code ⟨pc, s, [], 0, st⟩ 11 ⟨k, s, [], 0, st⟩ := by
  subst h
  obtain ⟨push, op, fits, limit, _⟩ := p.jump
  refine (pushAddress push fits limit cd st (s := s)).trans (g' := 8) ?_
  refine step (o := .jump) op limit (Nat.le_of_succ_le limit) ?_
  dsimp only [Machine.exec]
  rw [Machine.jumpTo, hit]
  rfl

theorem Placed.runJumpiZero (p : Placed (.jumpi (h := h) w) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (cd : CallData) (st : Nat → Nat) :
    Machine.Reaches cd code ⟨pc, 0 :: s, [], 0, st⟩ 13 ⟨stop, s, [], 0, st⟩ := by
  subst h
  obtain ⟨push, op, fits, limit, rfl⟩ := p.jumpi
  refine (pushAddress push fits limit cd st (s := 0 :: s)).trans (g' := 10) ?_
  exact step (o := .jumpi) op limit (Nat.le_of_succ_le (Nat.le_of_succ_le limit)) rfl

theorem Placed.runJumpiNonzero (p : Placed (.jumpi (h := h) w) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (hit : jumpTarget code a = some k) {x : Nat} (hx : x ≠ 0)
    (cd : CallData) (st : Nat → Nat) :
    Machine.Reaches cd code ⟨pc, x :: s, [], 0, st⟩ 13 ⟨k, s, [], 0, st⟩ := by
  subst h
  obtain ⟨push, op, fits, limit, _⟩ := p.jumpi
  refine (pushAddress push fits limit cd st (s := x :: s)).trans (g' := 10) ?_
  refine step (o := .jumpi) op limit (Nat.le_of_succ_le (Nat.le_of_succ_le limit)) ?_
  dsimp only [Machine.exec]
  rw [if_neg hx, Machine.jumpTo, hit]
  rfl

theorem runDest (hd : nth? code k = some .jumpdest) (hs : s.length ≤ 1024)
    (cd : CallData) (st : Nat → Nat) :
    Machine.Reaches cd code ⟨k, s, [], 0, st⟩ 1 ⟨k + 1, s, [], 0, st⟩ :=
  step (o := .jumpdest) hd hs hs rfl

/-- Store one result at offset zero and return exactly 32 bytes. -/
def returnWord : Fragment 1 none ⟨[], []⟩ :=
  .before .push0 (.before .mstore (.before (.push ⟨0, by decide⟩ 32) (.before .push0 .ret)))

theorem runReturn (p : Placed returnWord code pc stop ⟨⟩)
    (cd : CallData) (st : Nat → Nat) (x : Nat) :
    Machine.Ends cd code ⟨pc, [x], [], 0, st⟩ 13 (some ([x], st)) := by
  unfold returnWord at p
  obtain ⟨i, first, p⟩ := p.before
  obtain ⟨j, store, p⟩ := p.before
  obtain ⟨k, size, p⟩ := p.before
  obtain ⟨l, off, ret⟩ := p.before
  obtain ⟨atStore, rfl, _⟩ := store.op (o := .mstore) (peak := 2) rfl
  obtain ⟨atSize, rfl, _⟩ := size.op (o := .push ⟨0, by decide⟩ 32) (peak := 1) rfl
  obtain ⟨atOff, rfl, _⟩ := off.op (o := .push0) (peak := 2) rfl
  have atRet := (ret.op (o := .ret) (peak := 2) rfl).1
  have write : Machine.Reaches cd code ⟨i, [0, x], [], 0, st⟩ 6 ⟨i + 1, [], [x], 1, st⟩ := by
    have cost : Opcode.gasBound 0 [0, x] .mstore = 6 :=
      show 3 + (memoryGas (maxNat 0 (63 / 32)) - memoryGas 0) = 6 by decide
    rw [← cost]
    exact step atStore (show 2 ≤ 1024 by decide) (Nat.zero_le _) rfl
  have len : Machine.Reaches cd code ⟨i + 1, [], [x], 1, st⟩ 3 ⟨i + 2, [32], [x], 1, st⟩ :=
    step (o := .push ⟨0, by decide⟩ 32) atSize (Nat.zero_le _) (show 1 ≤ 1024 by decide) rfl
  have zero : Machine.Reaches cd code ⟨i + 2, [32], [x], 1, st⟩ 2 ⟨i + 3, [0, 32], [x], 1, st⟩ :=
    step (o := .push0) atOff (show 1 ≤ 1024 by decide) (show 2 ≤ 1024 by decide) rfl
  let m : Machine := ⟨i + 3, [0, 32], [x], 1, st⟩
  have room : m.stack.length ≤ 1024 := show 2 ≤ 1024 by decide
  have op : nth? code m.pc = some .ret := atRet
  have last : m.step cd code = some (.returned [x] st) := by
    rw [Machine.step, if_pos room, op]
    rfl
  have cost : m.gasBound code = 0 := by
    rw [Machine.gasBound, op]
    exact show Opcode.gasBound 1 [0, 32] .ret = 0 by decide
  have finish := Machine.Ends.returned last
  rw [cost] at finish
  have prefixRun := (Runs.push0 (s := [x]) rfl st first).trans write
  exact ((prefixRun.trans len).trans zero).ends finish

/-! ## Bringing an occurrence to the top of the stack -/

open Prelude Sonatina.Binding

universe v

variable {S : Type v} {Γ Θ : List S}

/-- Stack view of an occurrence environment, one word per position. -/
def words : {Γ : List S} → All (fun _ => Nat) Γ → List Nat
  | [], _ => []
  | _ :: _, s => s.1 :: words s.2

theorem words_length : {Γ : List S} → (s : All (fun _ => Nat) Γ) → (words s).length = Γ.length
  | [], _ => rfl
  | _ :: _, s => congrArg Nat.succ (words_length s.2)

/-- A checked rotation that extracts one operand and preserves the order
of every remaining occurrence. -/
structure Pick {S : Type v} {x : S} {Γ Θ : List S} (w : Split [x] Γ Θ) where
  code : Closed Θ.length (Γ.length + 1)
  gas : Nat
  sound : ∀ (cd : CallData) (s : All (fun _ => Nat) Θ),
    Runs code cd (words s) ((w.partition s).1.1 :: words (w.partition s).2) gas

private theorem lengthJoin (p t : List Nat) : (p ++ t).length = p.length + t.length := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons a p ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]

private theorem exchangeAt (p t : List Nat) (x y : Nat) :
    nth? (p ++ y :: t) p.length = some y ∧
    (p ++ y :: t).set p.length x = p ++ x :: t := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons a p ih => exact ⟨ih.1, congrArg (List.cons a) ih.2⟩

/-- The operand at depth n + 1 trades places with the top word. -/
theorem Runs.swapAt (width : n < 16) (access : n + 1 < h) {p : List Nat}
    (atN : p.length = n) (hs : (x :: (p ++ y :: s)).length = h) :
    Runs (.swap ⟨n, width⟩ access) cd (x :: (p ++ y :: s)) (y :: (p ++ x :: s)) 3 := by
  subst n
  subst h
  refine Runs.single (.swap ⟨p.length, width⟩) _ ?_ (Nat.le_refl _) ?_ ?_
  · rfl
  · rw [List.length_cons, List.length_cons, lengthJoin, lengthJoin]
    exact Nat.le_refl _
  · intro code pc st
    dsimp only [Machine.exec, exchange]
    rw [(exchangeAt p s x y).1, (exchangeAt p s x y).2]
    rfl

theorem Runs.swap (hs : s.length = h) :
    Runs (.swap (h := h + 2) ⟨0, by decide⟩ (Nat.succ_lt_succ (Nat.succ_pos _))) cd
      (x :: y :: s) (y :: x :: s) 3 := by
  subst h
  intro _ _ _ st placed
  exact Runs.swapAt (by decide : 0 < 16) (Nat.succ_lt_succ (Nat.succ_pos _))
    (p := []) (x := x) (y := y) (s := s) rfl rfl st placed

private theorem snoc (p : List Nat) (nonempty : 0 < p.length) :
    ∃ q a, p = q ++ [a] := by
  induction p with
  | nil => cases nonempty
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons _ _ =>
      obtain ⟨q, a, hq⟩ := ih (Nat.succ_pos _)
      exact ⟨x :: q, a, congrArg (List.cons x) hq⟩

private theorem snocAppend (p : List Nat) (a : Nat) (t : List Nat) :
    (p ++ [a]) ++ t = p ++ a :: t := by
  induction p with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- SWAP1 through SWAP(n+1) rotate just the selected prefix. -/
private def rotate {h : Nat} : (n : Nat) → n < 16 → n + 1 < h → Closed h h
  | 0, width, access => .swap ⟨0, width⟩ access
  | n + 1, width, access =>
    .before (rotate n (Nat.lt_of_succ_lt width) (Nat.lt_of_succ_lt access))
      (.swap ⟨n + 1, width⟩ access)

private theorem rotateRuns (width : n < 16) (access : n + 1 < h) (p : List Nat)
    (hp : p.length = n + 1) (hs : (p ++ x :: s).length = h) :
    Runs (rotate n width access) cd (p ++ x :: s) (x :: (p ++ s)) ((n + 1) * 3) := by
  induction n generalizing p x s
  all_goals
    obtain ⟨q, a, rfl⟩ := snoc p (hp ▸ Nat.succ_pos _)
    rw [lengthJoin] at hp
    have hq := Nat.succ.inj hp
    rw [snocAppend] at hs
    rw [snocAppend, snocAppend]
  case zero =>
    cases List.length_eq_zero_iff.mp hq
    rw [rotate]
    intro _ _ _ st placed
    exact Runs.swapAt width access (p := []) rfl hs st placed
  case succ n ih =>
    rw [Nat.succ_mul, rotate]
    have start : Runs _ cd (q ++ a :: x :: s) (a :: (q ++ x :: s)) _ :=
      ih (s := x :: s) (x := a) (Nat.lt_of_succ_lt width) (Nat.lt_of_succ_lt access) q hq hs
    intro _ _ _ st placed
    refine Runs.then start (Runs.swapAt width access hq ?_) st placed
    rw [List.length_cons, lengthJoin, List.length_cons]
    rw [lengthJoin, List.length_cons, List.length_cons] at hs
    exact hs

private def position : {A Γ Θ : List S} → Split A Γ Θ → Nat
  | _, _, _, .nil => 0
  | _, _, _, .left _ => 0
  | _, _, _, .right w => position w + 1
termination_by structural _ _ _ w => w

private theorem positionBound {x : S} : {Γ Θ : List S} → (w : Split [x] Γ Θ) →
    position w < Θ.length ∧ Θ.length = Γ.length + 1
  | _, _, .left w => ⟨Nat.succ_pos _, congrArg Nat.succ (congrArg List.length w.emptyLeftInv.symm)⟩
  | _, _, .right w => ⟨Nat.succ_lt_succ (positionBound w).1, congrArg Nat.succ (positionBound w).2⟩

private theorem positionSpec {x : S} : {Γ Θ : List S} → (w : Split [x] Γ Θ) →
    (s : All (fun _ => Nat) Θ) → ∃ p t, p.length = position w ∧
    words s = p ++ (w.partition s).1.1 :: t ∧ words (w.partition s).2 = p ++ t
  | _, _, .left w, s => by
    cases w.emptyLeftInv
    exact ⟨[], words s.2, rfl, rfl, congrArg words (w.partitionEmptyLeft s.2)⟩
  | _, _, .right w, s => by
    obtain ⟨p, t, hp, l, r⟩ := positionSpec w s.2
    exact ⟨s.1 :: p, t, congrArg Nat.succ hp, congrArg (List.cons s.1) l,
      congrArg (List.cons s.1) r⟩

private theorem Runs.changeHeight {f : Closed n m} (run : Runs f cd s t g) (e : m = h) :
    Runs (e ▸ f : Closed n h) cd s t g := by
  cases e
  exact run

/-- A non-head occurrence is accessible exactly through SWAP1 … SWAP16.
A head occurrence needs no instruction. -/
def pick {x y : S} (w : Split [x] Γ Θ) : Option (Pick (w.right (x := y))) :=
  if width : position w < 16 then
    let bound := positionBound w
    let access := Nat.succ_lt_succ bound.1
    let code := rotate (position w) width access
    let e : Θ.length + 1 = (y :: Γ).length + 1 := congrArg Nat.succ bound.2
    some ⟨e ▸ code, (position w + 1) * 3, by
      intro cd s
      obtain ⟨p, t, hp, l, r⟩ := positionSpec w s.2
      change Runs _ cd (s.1 :: words s.2)
        ((w.partition s.2).1.1 :: s.1 :: words (w.partition s.2).2) _
      rw [l, r]
      have len := words_length s.2
      rw [l] at len
      intro _ _ _ st placed
      refine Runs.changeHeight (f := code) ?_ e st placed
      exact rotateRuns width access (s.1 :: p) (congrArg Nat.succ hp)
        (congrArg Nat.succ len)⟩
  else none

end Sonatina.Typed
