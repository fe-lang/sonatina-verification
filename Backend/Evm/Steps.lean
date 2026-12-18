import Backend.Evm.Typed
import Sonatina.Backend.Machine

/-!
# Execution of placed fragments

A straight-line block transforms its stack and world in its enclosing
program. `RunsWith` tracks the resulting world, checks access permissions
and bounds the gas used at every placement. `Runs` preserves any world
verbatim, has an exact charge and performs no storage or log accesses.
Jump rules take the exact destination from the enclosing block's placement.
-/

set_option autoImplicit false
namespace Sonatina.Typed

abbrev Closed (n m : Nat) := Fragment n (some m) ⟨[], []⟩

namespace Lower

abbrev Within := Backend.Within

set_option backward.match.sparseCases false in
def plus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

theorem addBound {x y : Option Nat} {g h : Nat}
    (l : Within x g) (r : Within y h) : Within (plus x y) (g+h) := by
  cases x <;> cases y <;> first | exact True.intro | exact Nat.add_le_add l r

end Lower

/-- A placed transition with an upper bound on its charge. The actual
charge can be smaller if a prefix has already paid for memory. -/
def RunsWith {n m : Nat} (f : Closed n m) (cd : CallData) (allowed : Access → Prop)
    (s : List Nat) (w : World) (t : List Nat) (w' : World) (bound : Option Nat) : Prop :=
  ∀ {code pc stop}, Placed f code pc stop ⟨⟩ →
    ∃ g, Lower.Within bound g ∧ Machine.ReachesIn cd code allowed ⟨pc, s, w⟩ g ⟨stop, t, w'⟩

/-- An exact pure transition at any world and with no permissions. -/
def Runs {n m : Nat} (f : Closed n m) (cd : CallData) (s t : List Nat) (gas : Nat) : Prop :=
  ∀ {code pc stop} (w : World), Placed f code pc stop ⟨⟩ →
    Machine.ReachesIn cd code (fun _ => False) ⟨pc, s, w⟩ gas ⟨stop, t, w⟩

variable {allowed : Access → Prop} {cd : CallData} {code : List Opcode} {pc stop k : Nat}
  {n h m : Nat} {s t u : List Nat} {x y g g' : Nat}

private theorem step {a b : Machine} {o : Opcode}
    (op : nth? code a.pc = some o) (start : a.stack.length ≤ 1024)
    (finish : b.stack.length ≤ 1024)
    (permitted : ∀ k, Machine.storageKey o a.stack = some k → allowed k)
    (exec : a.exec cd code o = some (.next b)) :
    Machine.ReachesIn cd code allowed a (o.gasBound a.world.activeWords a.stack) b := by
  have ok : a.step cd code = some (.next b) := by
    rw [Machine.step, if_pos start, op, Option.bind_some, exec]
    exact if_pos finish
  have permit : ∀ k, a.access code = some k → allowed k := by
    rw [Machine.access, op]
    exact permitted
  have run := Machine.ReachesIn.step ok permit (.refl _)
  rw [Machine.gasBound, op] at run
  exact run

theorem Runs.withWorld {f : Closed n m} (a : Runs f cd s t g) (w : World) :
    RunsWith f cd allowed s w t w (some g) :=
  fun p => ⟨g, Nat.le_refl _, (a w p).mono fun _ h => h.elim⟩

/-- A cap for the expansion charge at any prior high-water mark. -/
theorem memoryGasCap (aw hi : Nat) :
    memoryGas (maxNat aw hi) - memoryGas aw ≤ memoryGas hi := by
  unfold maxNat
  split
  · exact Nat.sub_le _ _
  · rw [Nat.sub_self]; exact Nat.zero_le _

private theorem lengthJoin (p t : List Nat) : (p ++ t).length = p.length + t.length := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons a p ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]

namespace RunsWith

variable {w w' w'' : World}

theorem «then» {g g' : Option Nat} {f : Closed n h} {q : Closed h m}
    (a : RunsWith f cd allowed s w t w' g) (b : RunsWith q cd allowed t w' u w'' g') :
    RunsWith (f.before q) cd allowed s w u w'' (Lower.plus g g') := by
  intro _ _ _ p
  obtain ⟨_, l, r⟩ := p.before
  obtain ⟨_, le, x⟩ := a l
  obtain ⟨_, le', y⟩ := b r
  exact ⟨_, Lower.addBound le le', x.trans y⟩

theorem single {f : Closed n m} (o : Opcode) (peak : Nat)
    (op : Single f o peak) (start : s.length ≤ peak) (finish : t.length ≤ peak)
    (permitted : ∀ k, Machine.storageKey o s = some k → allowed k)
    (exec : ∀ (code : List Opcode) (pc : Nat),
      Machine.exec cd code ⟨pc, s, w⟩ o = some (.next ⟨pc + 1, t, w'⟩))
    (cost : o.gasBound w.activeWords s ≤ g) :
    RunsWith f cd allowed s w t w' (some g) := by
  intro code pc stop p
  obtain ⟨atPc, rfl, limit⟩ := p.op op
  exact ⟨_, cost, step atPc (Nat.le_trans start limit) (Nat.le_trans finish limit)
    permitted (exec code pc)⟩

theorem host (op : HostOp) (hs : s.length = h + op.pops) (ht : t.length = h + op.pushes)
    (permitted : ∀ k, Machine.storageKey (.host op) s = some k → allowed k)
    (ok : ∀ pc, Machine.interact cd ⟨pc,s,w⟩ op = some ⟨pc+1,t,w'⟩) :
    RunsWith (.host (h := h) op) cd allowed s w t w' (some (op.gasBound w.activeWords s)) := by
  refine single _ _ (.host op) ?_ ?_ permitted ?_ (Nat.le_refl _)
  · rw [hs]
    apply Nat.add_le_add_left
    change op.pops ≤ if op.pops ≤ op.pushes then op.pushes else op.pops
    split
    · assumption
    · exact Nat.le_refl _
  · rw [ht]
    apply Nat.add_le_add_left
    change op.pushes ≤ if op.pops ≤ op.pushes then op.pushes else op.pops
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_le (by assumption)
  · intro code pc; rw [Machine.exec, ok]; rfl

theorem sload (hs : s.length = h) (w : World) (ok : allowed (.sload (wrap256 x))) :
    RunsWith (.sload (h := h)) cd allowed (x :: s) w
      (wrap256 (w.storage (wrap256 x)) :: s) w (some 2100) := by
  subst h
  exact single .sload _ .sload (Nat.le_refl _) (Nat.le_refl _)
    (fun _ h => Option.some.inj h ▸ ok) (fun _ _ => rfl) (Nat.le_refl _)

theorem sstore (hs : s.length = h) (w : World) (ok : allowed (.sstore (wrap256 x))) :
    RunsWith (.sstore (h := h)) cd allowed (x :: y :: s) w s
      { w with storage := if w.present cd then Machine.store w.storage x y else w.storage } (some 22100) := by
  subst h
  exact single .sstore _ .sstore (Nat.le_refl _) (Nat.le_add_right _ 2)
    (fun _ h => Option.some.inj h ▸ ok) (fun _ _ => rfl) (Nat.le_refl _)

theorem sstorePresent (hs : s.length = h) (w : World) (present : w.present cd = true)
    (ok : allowed (.sstore (wrap256 x))) :
    RunsWith (.sstore (h := h)) cd allowed (x :: y :: s) w s
      { w with storage := Machine.store w.storage x y } (some 22100) := by
  intro code pc stop placed
  have run := sstore (cd := cd) (y := y) hs w ok placed
  rw [if_pos present] at run
  exact run

theorem tload (hs : s.length = h) (w : World) (ok : allowed (.tload (wrap256 x))) :
    RunsWith (.tload (h := h)) cd allowed (x :: s) w
      (wrap256 (w.transient (wrap256 x)) :: s) w (some 100) := by
  subst h
  exact single .tload _ .tload (Nat.le_refl _) (Nat.le_refl _)
    (fun _ h => Option.some.inj h ▸ ok) (fun _ _ => rfl) (Nat.le_refl _)

theorem tstore (hs : s.length = h) (w : World) (ok : allowed (.tstore (wrap256 x))) :
    RunsWith (.tstore (h := h)) cd allowed (x :: y :: s) w s
      { w with transient := if w.present cd then Machine.store w.transient x y else w.transient } (some 100) := by
  subst h
  exact single .tstore _ .tstore (Nat.le_refl _) (Nat.le_add_right _ 2)
    (fun _ h => Option.some.inj h ▸ ok) (fun _ _ => rfl) (Nat.le_refl _)

theorem selfbalance (hs : s.length = h) (w : World) (ok : allowed .selfbalance) :
    RunsWith (.selfbalance (h := h)) cd allowed s w
      (wrap256 (w.balance cd) :: s) w (some 5) := by
  subst h
  exact single .selfbalance _ .selfbalance (Nat.le_succ _) (Nat.le_refl _)
    (fun _ h => Option.some.inj h ▸ ok) (fun _ _ => rfl) (Nat.le_refl _)

theorem mstore (hs : s.length = h) (w : World) :
    RunsWith (.mstore (h := h)) cd allowed (x :: y :: s) w s
      { w.expand x 32 with memory := memWriteWord w.memory x y } (some (3 + memoryGas (memWords x 32))) := by
  subst h
  exact single (f := .mstore (h := s.length)) .mstore (s.length + 2) rfl
    (Nat.le_refl _) (Nat.le_add_right _ 2) (fun _ e => nomatch e)
    (fun _ _ => rfl) (Nat.add_le_add_left (memoryGasCap w.activeWords (memWords x 32)) 3)

theorem mload (hs : s.length = h) (w : World) :
    RunsWith (.mload (h := h)) cd allowed (x :: s) w
      (memReadWord w.memory x :: s) (w.expand x 32) (some (3 + memoryGas (memWords x 32))) := by
  subst h
  exact single (f := .mload (h := s.length)) .mload (s.length + 1) rfl
    (Nat.le_refl _) (Nat.le_refl _) (fun _ e => nomatch e)
    (fun _ _ => rfl) (Nat.add_le_add_left (memoryGasCap w.activeWords (memWords x 32)) 3)

theorem keccak256 (hs : s.length = h) (w : World) :
    RunsWith (.keccak256 (h := h)) cd allowed (x :: y :: s) w
      (wrap256 (cd.hash (memReadBytes w.memory x y)) :: s) (w.expand x y)
      (some (30 + 6 * ((y + 31) / 32) + memoryGas (memWords x y))) := by
  subst h
  exact single .keccak256 _ .keccak256 (Nat.le_refl _) (Nat.le_succ _) (fun _ e => nomatch e)
    (fun _ _ => rfl) (Nat.add_le_add_left (memoryGasCap w.activeWords (memWords x y)) _)

theorem log (n : Fin 5) {topics : List Nat} (hn : topics.length = n.val)
    (hs : s.length = h) (w : World) (ok : allowed .log) :
    RunsWith (.log (h := h) n) cd allowed (x :: y :: (topics ++ s)) w s
      { w.expand x y with logs := w.logs ++ [⟨topics, memReadBytes w.memory x y⟩] }
      (some (375 + 375 * n.val + 8 * y + memoryGas (memWords x y))) := by
  subst h
  refine single (.log n) _ (.log n) ?_ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 2))
    (fun _ h => Option.some.inj h ▸ ok) ?_
    (Nat.add_le_add_left (memoryGasCap w.activeWords (memWords x y)) _)
  · change (topics ++ s).length + 2 ≤ _
    rw [lengthJoin, hn, Nat.add_comm n.val]
    exact Nat.le_refl _
  · intro code pc
    dsimp only [Machine.exec]
    have enough : topics.length ≤ (topics ++ s).length := by
      rw [lengthJoin]
      exact Nat.le_add_right _ _
    rw [← hn, if_pos enough, List.take_left, List.drop_left]

end RunsWith

/-- CODESIZE and CODECOPY inspect the enclosing image, including its trailing
data, so their results refer to the code in the placement witness. -/
theorem runCodeSize (hs : s.length = h) (w : World)
    (p : Placed (.codesize (h := h)) code pc stop ⟨⟩) :
    Machine.ReachesIn cd code allowed ⟨pc, s, w⟩ 2
      ⟨stop, wrap256 ((encode code).length + cd.codeTail.length) :: s, w⟩ := by
  subst h
  obtain ⟨o,rfl,hp⟩ := p.op .codesize
  exact step (a := ⟨pc, s, w⟩)
    (b := ⟨pc+1, wrap256 ((encode code).length + cd.codeTail.length) :: s, w⟩)
    (o := .codesize) o (Nat.le_trans (Nat.le_succ _) hp) hp (fun _ e => nomatch e) rfl

theorem runCodeCopy {src len : Nat} (hs : s.length = h) (w : World)
    (p : Placed (.codecopy (h := h)) code pc stop ⟨⟩) :
    Machine.ReachesIn cd code allowed ⟨pc, x :: src :: len :: s, w⟩
      (3 + 3 * ((len + 31) / 32) + expansion w.activeWords x len)
      ⟨stop,s,{ w.expand x len with memory := memWriteBytes w.memory x (codeSlice cd code src len) }⟩ := by
  subst h
  obtain ⟨o,rfl,hp⟩ := p.op .codecopy
  exact step (a := ⟨pc, x :: src :: len :: s, w⟩)
    (b := ⟨pc+1,s,{ w.expand x len with memory := memWriteBytes w.memory x (codeSlice cd code src len) }⟩)
    (o := .codecopy) o hp (Nat.le_trans (Nat.le_add_right _ 3) hp) (fun _ e => nomatch e) rfl

theorem Runs.then {f : Closed n h} {q : Closed h m}
    (a : Runs f cd s t g) (b : Runs q cd t u g') :
    Runs (f.before q) cd s u (g + g') := by
  intro _ _ _ w p
  obtain ⟨_, l, r⟩ := p.before
  exact (a w l).trans (b w r)

namespace Runs

/-- Introduce a pure instruction by its local stack action. The placement
supplies the actual opcode and stack bound in every program. -/
theorem single {f : Closed n m} (o : Opcode) (peak : Nat)
    (op : Single f o peak) (start : s.length ≤ peak) (finish : t.length ≤ peak)
    (clean : Machine.storageKey o s = none)
    (cost : ∀ aw, o.gasBound aw s = g)
    (exec : ∀ (code : List Opcode) (pc : Nat) (w : World),
      Machine.exec cd code ⟨pc, s, w⟩ o = some (.next ⟨pc + 1, t, w⟩)) :
    Runs f cd s t g := by
  intro code pc stop w p
  obtain ⟨atPc, rfl, limit⟩ := p.op op
  rw [← cost w.activeWords]
  exact step atPc (Nat.le_trans start limit) (Nat.le_trans finish limit)
    (fun _ eq => nomatch clean.symm.trans eq) (exec code pc w)

theorem exp (hs : s.length = h) :
    Runs (.exp (h := h)) cd (x :: y :: s)
      ((Scalar.exp (Scalar.ofNat x) (Scalar.ofNat y)).val :: s) (Scalar.expGas y) := by
  subst h
  exact single .exp _ .exp (Nat.le_refl _) (Nat.le_succ _) rfl
    (fun _ => rfl) (fun _ _ _ => rfl)

theorem push0 (hs : s.length = h) :
    Runs (.push0 (h := h)) cd s (0 :: s) 2 := by
  subst h
  exact single (f := .push0 (h := s.length)) .push0 (s.length + 1) rfl
    (Nat.le_succ _) (Nat.le_refl _) rfl (fun _ => rfl) (fun _ _ _ => rfl)

theorem push (w : Fin 32) (v : Nat) (hs : s.length = h) :
    Runs (.push (h := h) w v) cd s (v % 256 ^ (w.val + 1) :: s) 3 := by
  subst h
  exact single (f := .push (h := s.length) w v) (.push w v) (s.length + 1) rfl
    (Nat.le_succ _) (Nat.le_refl _) rfl (fun _ => rfl) (fun _ _ _ => rfl)

theorem pushSymbol (name : String) (hs : s.length = h) :
    Runs (.pushSymbol (h := h) name) cd s (wrap256 (cd.imm name) :: s) 3 := by
  subst h
  exact single (f := .pushSymbol (h := s.length) name) (.pushSymbol name) (s.length + 1) rfl
    (Nat.le_succ _) (Nat.le_refl _) rfl (fun _ => rfl) (fun _ _ _ => rfl)

/-- A single stack/environment rule for every descriptor in the plain table. -/
theorem plain (op : PlainOp) (hs : s.length = h + op.pops) (ht : t.length = h + op.pushes)
    (he : op.eval cd s = some t) : Runs (.plain (h := h) op) cd s t op.gas := by
  refine single (.plain op) _ (.plain op) ?_ ?_ rfl (fun _ => rfl) ?_
  · rw [hs]
    apply Nat.add_le_add_left
    change op.pops ≤ if op.pops ≤ op.pushes then op.pushes else op.pops
    split
    · assumption
    · exact Nat.le_refl _
  · rw [ht]
    apply Nat.add_le_add_left
    change op.pushes ≤ if op.pops ≤ op.pushes then op.pushes else op.pops
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_le (by assumption)
  · intro code pc w
    dsimp only [Machine.exec]
    rw [he]
    rfl

theorem add (hs : s.length = h) :
    Runs (.add (h := h)) cd (x :: y :: s) (wrap256 (x + y) :: s) 3 := by
  subst h
  exact plain .add (h := s.length) rfl rfl rfl

theorem mul (hs : s.length = h) :
    Runs (.mul (h := h)) cd (x :: y :: s) (wrap256 (x * y) :: s) 5 := by
  subst h
  exact plain .mul (h := s.length) rfl rfl rfl

theorem sub (hs : s.length = h) :
    Runs (.sub (h := h)) cd (x :: y :: s)
      (wrap256 (wordMod + wrap256 x - wrap256 y) :: s) 3 := by
  subst h
  exact plain .sub (h := s.length) rfl rfl rfl

theorem iszero (hs : s.length = h) :
    Runs (.iszero (h := h)) cd (x :: s) ((if wrap256 x = 0 then 1 else 0) :: s) 3 := by
  subst h
  exact plain .iszero (h := s.length) rfl rfl rfl

theorem calldataload (hs : s.length = h) :
    Runs (.calldataload (h := h)) cd (x :: s) (wrap256 (cd.word x) :: s) 3 := by
  subst h
  exact plain .calldataload (h := s.length) rfl rfl rfl

theorem pop (hs : s.length = h) :
    Runs (.pop (h := h)) cd (x :: s) s 2 := by
  subst h
  exact plain .pop (h := s.length) rfl rfl rfl

end Runs

variable {a : Nat} {w : Fin 32}

private theorem pushAddress (op : nth? code pc = some (.push w a))
    (fits : a < 256 ^ (w.val + 1)) (hs : s.length + 1 ≤ 1024) (cd : CallData)
    (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, s, st⟩ 3 ⟨pc + 1, a :: s, st⟩ := by
  refine step (o := .push w a) op (Nat.le_of_succ_le hs) hs (fun _ h => nomatch h) ?_
  change some (Machine.advance _ (a % 256 ^ (w.val + 1) :: s)) = _
  rw [immediate_exact fits]
  rfl

/-- Reading a label pushes its checked, untruncated byte address. -/
theorem Placed.runPushLabel {targetHeight : Nat}
    (p : Placed (.pushLabel (h := h) w targetHeight) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, s, st⟩ 3 ⟨stop, a :: s, st⟩ := by
  obtain ⟨op, fits, limit, rfl⟩ := p.pushLabel
  exact pushAddress op fits (hs ▸ limit) cd st

/-- A dynamic jump consumes the PC on the stack. The continuation supplies
the destination proof and the full height bound including any caller suffix. -/
theorem Placed.runJumpDyn (p : Placed (.jumpDyn (h := h)) code pc stop ⟨⟩)
    (room : s.length + 1 ≤ 1024) (hit : jumpTarget code a = some k) (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, a :: s, st⟩ 8 ⟨k, s, st⟩ := by
  have op := (p.op (o := .jump) (peak := h + 1) rfl).1
  refine step (o := .jump) op room (Nat.le_of_succ_le room) (fun _ h => nomatch h) ?_
  dsimp only [Machine.exec]
  rw [Machine.jumpTo, hit]
  rfl

/-- The entry jump preserves all arguments, the return address, and the caller suffix.
Use `Placed.callPeak` at the destination to establish room for the callee. -/
theorem Placed.runCallJump {suffix peak : Nat}
    (p : Placed (.callJump w h suffix peak) code pc stop (a, ⟨⟩))
    (hs : s.length = h + suffix) (hit : jumpTarget code a = some k) (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, s, st⟩ 11 ⟨k, s, st⟩ := by
  obtain ⟨push, op, fits, limit, _⟩ := p.callJump
  rw [← hs] at limit
  refine (pushAddress push fits limit cd st (s := s)).trans (g' := 8) ?_
  refine step (o := .jump) op limit (Nat.le_of_succ_le limit) (fun _ h => nomatch h) ?_
  dsimp only [Machine.exec]
  rw [Machine.jumpTo, hit]
  rfl

/-- Transfer to the particular entry justified by the binding. -/
theorem Placed.runJump (p : Placed (.jump (h := h) w) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (hit : jumpTarget code a = some k) (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, s, st⟩ 11 ⟨k, s, st⟩ := by
  subst h
  obtain ⟨push, op, fits, limit, _⟩ := p.jump
  refine (pushAddress push fits limit cd st (s := s)).trans (g' := 8) ?_
  refine step (o := .jump) op limit (Nat.le_of_succ_le limit) (fun _ h => nomatch h) ?_
  dsimp only [Machine.exec]
  rw [Machine.jumpTo, hit]
  rfl

theorem Placed.runJumpiZero (p : Placed (.jumpi (h := h) w) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, 0 :: s, st⟩ 13 ⟨stop, s, st⟩ := by
  subst h
  obtain ⟨push, op, fits, limit, rfl⟩ := p.jumpi
  refine (pushAddress push fits limit cd st (s := 0 :: s)).trans (g' := 10) ?_
  exact step (o := .jumpi) op limit (Nat.le_of_succ_le (Nat.le_of_succ_le limit)) (fun _ h => nomatch h) rfl

theorem Placed.runJumpiNonzero (p : Placed (.jumpi (h := h) w) code pc stop (a, ⟨⟩))
    (hs : s.length = h) (hit : jumpTarget code a = some k) {x : Nat} (hx : x ≠ 0)
    (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨pc, x :: s, st⟩ 13 ⟨k, s, st⟩ := by
  subst h
  obtain ⟨push, op, fits, limit, _⟩ := p.jumpi
  refine (pushAddress push fits limit cd st (s := x :: s)).trans (g' := 10) ?_
  refine step (o := .jumpi) op limit (Nat.le_of_succ_le (Nat.le_of_succ_le limit)) (fun _ h => nomatch h) ?_
  dsimp only [Machine.exec]
  rw [if_neg hx, Machine.jumpTo, hit]
  rfl

theorem runDest (hd : nth? code k = some .jumpdest) (hs : s.length ≤ 1024)
    (cd : CallData) (st : World) :
    Machine.ReachesIn cd code allowed ⟨k, s, st⟩ 1 ⟨k + 1, s, st⟩ :=
  step (o := .jumpdest) hd hs hs (fun _ h => nomatch h) rfl

/-- A terminal opcode checks its entry height and performs no storage or log access. -/
private theorem terminal {f : Fragment h none ⟨[], []⟩} {w : World} {out : Outcome}
    (p : Placed f code pc stop ⟨⟩) (o : Opcode) (single : Single f o h)
    (hs : s.length = h) (clean : Machine.storageKey o s = none)
    (exec : Machine.exec cd code ⟨pc,s,w⟩ o = some (.halt out)) :
    Machine.EndsIn cd code allowed ⟨pc,s,w⟩ (o.gasBound w.activeWords s) out := by
  have room : s.length ≤ 1024 := hs.symm ▸ p.entry
  have op := (p.op single).1
  let m : Machine := ⟨pc,s,w⟩
  have atPc : nth? code m.pc = some o := op
  have last : m.step cd code = some (.halt out) := by
    rw [Machine.step, if_pos room, atPc, Option.bind_some, exec]
    rfl
  have permit : ∀ k, m.access code = some k → allowed k := by
    rw [Machine.access, atPc]
    exact fun _ h => nomatch clean.symm.trans h
  have finish := Machine.EndsIn.halt last permit
  rw [Machine.gasBound, atPc] at finish
  exact finish

/-- The unit result commits the world without writing a memory slice. -/
theorem runStop (p : Placed (.stop (h := 0)) code pc stop ⟨⟩) (cd : CallData) (w : World) :
    Machine.EndsIn cd code allowed ⟨pc, [], w⟩ 0 (.returned [] w.storage w.logs w.transient w.snapshot) :=
  terminal p .stop .stop rfl rfl rfl

/-- A byte slice can begin at any offset. Returning it commits storage and logs. -/
theorem runReturnSlice (p : Placed (.ret (h := h)) code pc stop ⟨⟩)
    (hs : s.length = h) (cd : CallData) (w : World) (off len : Nat) :
    Machine.EndsIn cd code allowed ⟨pc, off :: len :: s, w⟩ (expansion w.activeWords off len)
      (.returned (memReadBytes w.memory off len) w.storage w.logs w.transient w.snapshot) :=
  terminal p .ret rfl (congrArg (· + 2) hs) rfl rfl

/-- Revert reports the slice but discards the world. -/
theorem runRevertSlice (p : Placed (.revert (h := h)) code pc stop ⟨⟩)
    (hs : s.length = h) (cd : CallData) (w : World) (off len : Nat) :
    Machine.EndsIn cd code allowed ⟨pc, off :: len :: s, w⟩ (expansion w.activeWords off len)
      (.reverted (memReadBytes w.memory off len)) :=
  terminal p .revert rfl (congrArg (· + 2) hs) rfl rfl

private theorem noExpansion {aw off len : Nat} (paid : memWords off len ≤ aw) :
    expansion aw off len = 0 := by
  unfold expansion maxNat
  split
  · rw [Nat.le_antisymm paid (by assumption), Nat.sub_self]
  · exact Nat.sub_self _

/-- Abort with empty return data. The live stack suffix needs no cleanup. -/
def revertCode {h : Nat} : Fragment h none ⟨[], []⟩ :=
  .before .push0 (.before .push0 .revert)

theorem runRevert (p : Placed (revertCode (h := h)) code pc stop ⟨⟩)
    (hs : s.length = h) (cd : CallData) (w : World) :
    Machine.EndsIn cd code allowed ⟨pc, s, w⟩ 4 (.reverted []) := by
  unfold revertCode at p
  obtain ⟨_, size, p⟩ := p.before
  obtain ⟨_, off, rev⟩ := p.before
  have finish := runRevertSlice (allowed := allowed) rev hs cd w 0 0
  rw [noExpansion (Nat.zero_le _)] at finish
  have first := Runs.push0 (cd := cd) hs w size
  have second := Runs.push0 (cd := cd) (s := 0 :: s) (congrArg Nat.succ hs) w off
  exact ((first.trans second).mono (fun _ h => h.elim)).ends finish

/-- Store one result at offset zero and return exactly 32 bytes. -/
def returnWord : Fragment 1 none ⟨[], []⟩ :=
  .before .push0 (.before .mstore (.before (.push ⟨0, by decide⟩ 32) (.before .push0 .ret)))

/-- MSTORE pays at most one new word. The immediately following RETURN
reads the same slice and pays no additional expansion. -/
theorem runReturn (p : Placed returnWord code pc stop ⟨⟩)
    (cd : CallData) (w : World) (x : Nat) :
    ∃ g, g ≤ 13 ∧ Machine.EndsIn cd code allowed ⟨pc, [x], w⟩ g
      (.returned (beBytes 32 x) w.storage w.logs w.transient w.snapshot) := by
  unfold returnWord at p
  obtain ⟨_, first, p⟩ := p.before
  obtain ⟨_, store, p⟩ := p.before
  obtain ⟨_, size, p⟩ := p.before
  obtain ⟨_, off, ret⟩ := p.before
  let w' := { w.expand 0 32 with memory := memWriteWord w.memory 0 x }
  have paid : memWords 0 32 ≤ w'.activeWords := by
    change memWords 0 32 ≤ maxNat w.activeWords (memWords 0 32)
    unfold maxNat
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_le (by assumption)
  have finish := runReturnSlice (s := []) (allowed := allowed) ret rfl cd w' 0 32
  rw [noExpansion paid] at finish
  change Machine.EndsIn _ _ _ _ _ (.returned (memReadBytes (memWriteWord w.memory 0 x) 0 32) _ _ _ _) at finish
  rw [memReadBytes_writeWord] at finish
  have zero := Runs.push0 (cd := cd) (s := [x]) rfl w first
  obtain ⟨g, le, write⟩ := RunsWith.mstore (allowed := allowed) (cd := cd) (s := [])
    (x := 0) (y := x) rfl w store
  change g ≤ 6 at le
  have len := Runs.push (cd := cd) ⟨0, by decide⟩ 32 (s := []) rfl w' size
  have addr := Runs.push0 (cd := cd) (s := [32]) rfl w' off
  have last := ((len.trans addr).mono (fun _ h => h.elim)).ends finish
  exact ⟨_, Nat.add_le_add (Nat.add_le_add_left le 2) (Nat.le_refl 5),
    ((zero.mono (fun _ h => h.elim)).trans write).ends last⟩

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
  refine Runs.single (.dup ⟨p.length, width⟩) _ ?_ (Nat.le_succ _) (Nat.le_refl _) rfl (fun _ => rfl) ?_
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
  refine Runs.single (.swap ⟨p.length, width⟩) _ ?_ (Nat.le_refl _) ?_ rfl (fun _ => rfl) ?_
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

/-- Subtract one modulo the word size. SWAP1 puts the counter on top for SUB. -/
def predWord {h : Nat} : Closed (h+1) (h+1) :=
  .before (.push ⟨0, by decide⟩ 1)
    (.before (.swap ⟨0, by decide⟩ (Nat.succ_lt_succ (Nat.succ_pos _))) .sub)

theorem Runs.predWord (hs : s.length = h) :
    Runs (Typed.predWord (h := h)) cd (x :: s) (wrap256 (wordMod + wrap256 x - 1) :: s) 9 :=
  Runs.then (Runs.push ⟨0, by decide⟩ 1 (s := x :: s) (congrArg Nat.succ hs))
    (Runs.then (Runs.swap (cd := cd) (x := 1) (y := x) hs) (Runs.sub (x := x) (y := 1) hs))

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
def rotate {h : Nat} : (n : Nat) → n < 16 → n + 1 < h → Closed h h
  | 0, width, access => .swap ⟨0, width⟩ access
  | n + 1, width, access =>
    .before (rotate n (Nat.lt_of_succ_lt width) (Nat.lt_of_succ_lt access))
      (.swap ⟨n + 1, width⟩ access)

theorem rotateRuns (width : n < 16) (access : n + 1 < h) (p : List Nat)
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
private def position : {ov : Bool} → {A Γ Θ : List S} → Sep ov A Γ Θ → Nat × Bool
  | _, _, _, _, .nil => (0, false)
  | _, _, _, _, .left _ => (0, false)
  | _, _, _, _, .both _ => (0, true)
  | _, _, _, _, .right w =>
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

theorem Runs.reindex {f : Closed n m} (run : Runs f cd s t g)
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
