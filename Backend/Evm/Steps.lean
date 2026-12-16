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

/-- A checked operand access preserves every occurrence needed by the continuation. -/
structure Pick {S : Type v} {x : S} {Γ Θ : List S} (w : Cover [x] Γ Θ) where
  code : Closed Θ.length (Γ.length + 1)
  gas : Nat
  sound : ∀ (cd : CallData) (s : All (fun _ => Nat) Θ),
    Runs code cd (words s) ((w.split s).1.1 :: words (w.split s).2) gas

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

/-- DUP1 through DUP16 copy a word directly without moving the prefix. -/
theorem Runs.dupAt (width : n < 16) (access : n < h) {p : List Nat}
    (atN : p.length = n) (hs : (p ++ x :: s).length = h) :
    Runs (.dup ⟨n, width⟩ access) cd (p ++ x :: s) (x :: (p ++ x :: s)) 3 := by
  subst n
  subst h
  refine Runs.single (.dup ⟨p.length, width⟩) _ ?_ (Nat.le_succ _) (Nat.le_refl _) ?_
  · rfl
  · intro code pc st
    dsimp only [Machine.exec]
    rw [(exchangeAt p s x x).1]
    rfl

theorem Runs.dup (hs : s.length = h) :
    Runs (.dup (h := h + 1) ⟨0, by decide⟩ (Nat.succ_pos _)) cd
      (x :: s) (x :: x :: s) 3 := by
  exact Runs.dupAt (n := 0) (by decide) (Nat.succ_pos _) (p := []) rfl (congrArg Nat.succ hs)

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

/-- The depth of the selected word and whether its continuation still needs it. -/
private def position : {A Γ Θ : List S} → Cover A Γ Θ → Nat × Bool
  | _, _, _, .nil => (0, false)
  | _, _, _, .left _ => (0, false)
  | _, _, _, .both _ => (0, true)
  | _, _, _, .right w =>
    let p := position w
    (p.1 + 1, p.2)

private theorem positionBound {x : S} : {Γ Θ : List S} → (w : Cover [x] Γ Θ) →
    (position w).1 < Θ.length ∧ Θ.length + (position w).2.toNat = Γ.length + 1
  | _, _, .left w => ⟨Nat.succ_pos _, congrArg Nat.succ (congrArg List.length w.emptyLeftInv.symm)⟩
  | _, _, .both w => ⟨Nat.succ_pos _,
    congrArg Nat.succ (congrArg Nat.succ (congrArg List.length w.emptyLeftInv.symm))⟩
  | _, _, .right w => ⟨Nat.succ_lt_succ (positionBound w).1,
    (Nat.succ_add _ _).trans (congrArg Nat.succ (positionBound w).2)⟩

private theorem positionSpec {x : S} : {Γ Θ : List S} → (w : Cover [x] Γ Θ) →
    (s : All (fun _ => Nat) Θ) → ∃ p t, p.length = (position w).1 ∧
    words s = p ++ (w.split s).1.1 :: t ∧
    words (w.split s).2 = p ++ (if (position w).2 then (w.split s).1.1 :: t else t)
  | _, _, .left w, s => by
    cases w.emptyLeftInv
    exact ⟨[], words s.2, rfl, rfl, congrArg words (w.splitEmptyLeft s.2)⟩
  | _, _, .both w, s => by
    cases w.emptyLeftInv
    exact ⟨[], words s.2, rfl, rfl, congrArg (List.cons s.1) (congrArg words (w.splitEmptyLeft s.2))⟩
  | _, _, .right w, s => by
    obtain ⟨p, t, hp, l, r⟩ := positionSpec w s.2
    exact ⟨s.1 :: p, t, congrArg Nat.succ hp, congrArg (List.cons s.1) l,
      congrArg (List.cons s.1) r⟩

private theorem Runs.reindex {f : Closed n m} (run : Runs f cd s t g)
    {n' m' : Nat} (a : n = n') (b : m = m') :
    Runs (cast (congr (congrArg Closed a) b) f) cd s t g := by
  cases a
  cases b
  exact run

/-- SWAP indices are one less than the depth. DUP indices equal the depth. -/
private def fetch (n : Nat) (shared : Bool) (access : n + 1 < h)
    (width : n + shared.toNat < 16) : Closed h (h + shared.toNat) :=
  match shared with
  | true => .dup ⟨n + 1, width⟩ access
  | false => rotate n width access

private theorem fetchRuns (shared : Bool) (access : n + 1 < h)
    (width : n + shared.toNat < 16) {p : List Nat}
    (hp : p.length = n + 1) (hs : (p ++ x :: s).length = h) :
    Runs (fetch n shared access width) cd (p ++ x :: s)
      (x :: (p ++ (if shared then x :: s else s))) (if shared then 3 else (n + 1) * 3) := by
  cases shared
  · exact rotateRuns width access p hp hs
  · exact Runs.dupAt width access hp hs

/-- A non-head last use at depth k requires SWAP1 … SWAPk. A shared
occurrence at depth k needs just DUP(k+1), leaving all slots in place. -/
def pick {x y : S} (w : Cover [x] Γ Θ) : Option (Pick (w.right (x := y))) :=
  let pos := position w
  if width : pos.1 + pos.2.toNat < 16 then
    let bound := positionBound w
    let access := Nat.succ_lt_succ bound.1
    let code := fetch pos.1 pos.2 access width
    let e : Θ.length + 1 + pos.2.toNat = (y :: Γ).length + 1 :=
      (Nat.succ_add _ _).trans (congrArg Nat.succ bound.2)
    some ⟨cast (congr (congrArg Closed rfl) e) code,
      if pos.2 then 3 else (pos.1 + 1) * 3, by
      intro cd s
      obtain ⟨p, t, hp, l, r⟩ := positionSpec w s.2
      change Runs _ cd (s.1 :: words s.2)
        ((w.split s.2).1.1 :: s.1 :: words (w.split s.2).2) _
      have len := words_length s.2
      rw [l] at len
      rw [l, r]
      intro _ _ _ st placed
      refine Runs.reindex (f := code) ?_ rfl e st placed
      exact fetchRuns pos.2 access width (p := s.1 :: p)
        (congrArg Nat.succ hp) (congrArg Nat.succ len)⟩
  else none

/-! ## Restricting a stack to a branch support -/

/-- A projection retains n already selected words on top of the stack.
The suffix is restricted in order, even for equal-typed occurrences. -/
structure Trim {S : Type v} {Γ Θ : List S} (n : Nat) (w : Thin Γ Θ) where
  code : Closed (n + Θ.length) (n + Γ.length)
  gas : Nat
  sound : ∀ (cd : CallData) (p : List Nat), p.length = n → ∀ s : All (fun _ => Nat) Θ,
    Runs code cd (p ++ words s) (p ++ words (w.select s)) gas

private def Trim.keep {x : S} {w : Thin Γ Θ} (q : Trim (n+1) w) :
    Trim n (w.keep (x := x)) := by
  have a : n + 1 + Θ.length = n + (x :: Θ).length := Nat.succ_add _ _
  have b : n + 1 + Γ.length = n + (x :: Γ).length := Nat.succ_add _ _
  refine ⟨cast (congr (congrArg Closed a) b) q.code, q.gas, ?_⟩
  intro cd p hp s
  have len : (p ++ [s.1]).length = n+1 := (lengthJoin _ _).trans (congrArg Nat.succ hp)
  have run : Runs _ cd _ _ _ := q.sound cd _ len s.2
  rw [snocAppend, snocAppend] at run
  intro _ _ _ st placed
  exact Runs.reindex run a b st placed

/-- Fragment constructors store their indexed heights. Compute them once,
then decrement only the input height as the projection discards words. -/
private def discardCode (n : Nat) (width : n ≤ 16) {i o : Nat} (fits : n ≤ i)
    (tail : Closed i o) : Closed (i+1) o :=
  match n with
  | 0 => .before .pop tail
  | k+1 => .before (rotate k width (Nat.succ_le_succ fits)) (.before .pop tail)

private def Trim.discard {x : S} {w : Thin Γ Θ} (q : Trim n w)
    (width : n ≤ 16) (i o : Nat) (hi : i = n + Θ.length) (ho : o = n + Γ.length) :
    Trim n (w.skip (x := x)) := by
  let tail : Closed i o := cast (congr (congrArg Closed hi.symm) ho.symm) q.code
  let body := discardCode n width (hi ▸ Nat.le_add_right _ _) tail
  refine ⟨cast (congr (congrArg Closed (congrArg Nat.succ hi)) ho) body, n*3 + (2 + q.gas), ?_⟩
  subst i o
  intro cd p hp s
  cases n with
  | zero =>
    rw [List.length_eq_zero_iff.mp hp, Nat.zero_add (2 + q.gas)]
    exact Runs.then (Runs.pop (s := words s.2) ((words_length _).trans (Nat.zero_add _).symm))
      (q.sound cd [] rfl s.2)
  | succ n =>
    have access : n + 1 < n + 1 + (x :: Θ).length := Nat.succ_le_succ (Nat.le_add_right _ _)
    have len : (p ++ words s.2).length = n+1 + Θ.length :=
      (lengthJoin _ _).trans (congr (congrArg Nat.add hp) (words_length _))
    intro _ _ _ st placed
    refine Runs.then (rotateRuns width access p hp ?_) (Runs.then (Runs.pop len) (q.sound cd p hp s.2)) st placed
    exact (lengthJoin _ _).trans (congr (congrArg Nat.add hp) (words_length s))

private def trimAux : {Γ Θ : List S} → (n : Nat) → (w : Thin Γ Θ) → (i o : Nat) →
    i = n + Θ.length → o = n + Γ.length → Option (Trim n w)
  | _, _, _, .nil, _, _, _, _ => some ⟨.skip, 0, by
      intro cd p hp s code pc stop st placed
      cases placed.skip
      exact .refl _⟩
  | _, _, n, .keep w, i, o, hi, ho =>
    (trimAux (n+1) w i o (hi.trans (Nat.succ_add _ _).symm)
      (ho.trans (Nat.succ_add _ _).symm)).map Trim.keep
  | _, _, n, .skip w, i, o, hi, ho =>
    if width : n ≤ 16 then
      let pred := congrArg Nat.pred hi
      (trimAux n w i.pred o pred ho).map fun q => q.discard width i.pred o pred ho
    else none

/-- Emit a POP for each skipped slot, rotating it past the kept prefix
when necessary. Keeping a slot contributes no instructions. -/
def trim (n : Nat) (w : Thin Γ Θ) : Option (Trim n w) :=
  trimAux n w (n + Θ.length) (n + Γ.length) rfl rfl

/-- A complete stack projection has no preceding live words. -/
def Trim.project {w : Thin Γ Θ} (q : Trim 0 w) : Closed Θ.length Γ.length :=
  cast (congr (congrArg Closed (Nat.zero_add _)) (Nat.zero_add _)) q.code

theorem Trim.run {w : Thin Γ Θ} (q : Trim 0 w) (cd : CallData) (s : All (fun _ => Nat) Θ) :
    Runs q.project cd (words s) (words (w.select s)) q.gas := by
  intro _ _ _ st placed
  exact Runs.reindex (q.sound cd [] rfl s) (Nat.zero_add _) (Nat.zero_add _) st placed

end Sonatina.Typed
