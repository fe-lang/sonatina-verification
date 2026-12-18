import Backend.Evm.Lower.Exits

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

set_option backward.match.sparseCases false in
def worst : Option Nat → Option Nat → Option Nat
  | some a, some b => some (Nat.max a b)
  | _, _ => none

theorem skipBound {x y : Option Nat} {g : Nat}
    (l : Within x g) : Within (plus x y) g := by
  cases x <;> cases y <;> first | exact True.intro | exact Nat.le_trans l (Nat.le_add_right _ _)

theorem worstLeft {x y : Option Nat} {g : Nat}
    (l : Within x g) : Within (worst x y) g := by
  cases x <;> cases y <;> try exact True.intro
  rename_i a b
  change g ≤ if a ≤ b then b else a
  split
  · exact Nat.le_trans l (by assumption)
  · exact l

theorem worstRight {x y : Option Nat} {g : Nat}
    (l : Within y g) : Within (worst x y) g := by
  cases x <;> cases y <;> try exact True.intro
  rename_i a b
  change g ≤ if a ≤ b then b else a
  split
  · exact l
  · exact Nat.le_trans l (Nat.le_of_not_le (by assumption))

inductive Result where
  | ret (data : Bytes)
  | jump (dest : Nat) (stack : List Nat)
  | abort (data : Bytes)
  | resume (addr : Nat) (stack : List Nat)

def pushTarget (a : Nat × Nat) (t : Targets) : Targets
  | 0 => a
  | n+1 => t n

def Finishes (cd : CallData) (code : List Opcode) (allowed : Access → Prop) (m : Machine)
    (bound : Option Nat) (r : Result) (final : World) : Prop :=
  ∃ g, Within bound g ∧ match r with
    | .ret x => Machine.EndsIn cd code allowed m g (.returned x final.storage final.logs final.transient final.snapshot)
    | .jump k xs => Machine.ReachesIn cd code allowed m g ⟨k, xs, final⟩
    | .abort data => Machine.EndsIn cd code allowed m g (.reverted data)
    | .resume addr xs => ∀ k, jumpTarget code addr = some k →
        Machine.ReachesIn cd code allowed m g ⟨k, xs, final⟩

variable {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t : List Nat} {r : Result}

theorem Finishes.prepend
    (path : Machine.ReachesIn cd code allowed ⟨pc,s,st⟩ g ⟨stop,t,midSt⟩)
    (done : Finishes cd code allowed ⟨stop,t,midSt⟩ b r dst) :
    Finishes cd code allowed ⟨pc,s,st⟩ (plus (some g) b) r dst := by
  cases r <;> obtain ⟨a, le, run⟩ := done <;>
    refine ⟨g+a, addBound (x := some g) (Nat.le_refl _) le, ?_⟩
  · exact path.ends run
  · exact path.trans run
  · exact path.ends run
  · exact fun k hit => path.trans (run k hit)

theorem Finishes.weaken {a : Option Nat} {state : Machine}
    (done : Finishes cd code allowed state b r dst) (le : ∀ {g}, Within b g → Within a g) :
    Finishes cd code allowed state a r dst := by
  obtain ⟨g, h, run⟩ := done
  exact ⟨g, le h, run⟩

theorem Finishes.mono {state : Machine} {more : Access → Prop}
    (done : Finishes cd code allowed state b r dst) (incl : ∀ j, allowed j → more j) :
    Finishes cd code more state b r dst := by
  cases r <;> obtain ⟨g, h, run⟩ := done <;> refine ⟨g, h, ?_⟩
  · exact run.mono incl
  · exact run.mono incl
  · exact run.mono incl
  · exact fun k hit => (run k hit).mono incl

structure Block (n : Nat) where
  live : List (Option Nat)
  falls : Option Nat
  body : Fragment n falls ⟨[], ports live⟩
  gas : Option Nat

def Block.Valid (x : Block n) (cd : CallData) (allowed : Access → Prop) (s : List Nat)
    (t : Targets) (r : Result) (st final : World) : Prop :=
  ∀ {code pc stop}, Placed x.body code pc stop (project x.live t) →
    Hits code x.live t → (x.falls ≠ none → (t 0).2 = stop) →
    Finishes cd code allowed ⟨pc,s,st⟩ x.gas r final

theorem Block.Valid.mono {x : Block n} {a : Targets} {more : Access → Prop}
    (ok : x.Valid cd allowed s a r st dst) (incl : ∀ j, allowed j → more j) :
    x.Valid cd more s a r st dst := by
  intro code pc stop p hits adj
  exact (ok p hits adj).mono incl

def Block.before (p : Closed m n) (g : Option Nat) (x : Block n) : Block m :=
  ⟨x.live, x.falls, p.before x.body, plus g x.gas⟩

theorem Block.Valid.step {g : Option Nat} {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid cd allowed t a r midSt dst)
    (run : RunsWith p cd allowed s st t midSt g) :
    (x.before p g).Valid cd allowed s a r st dst := by
  intro code pc stop atPc hits adj
  obtain ⟨_, first, next⟩ := Placed.before atPc
  obtain ⟨cost, le, path⟩ := run first
  refine (Finishes.prepend path (ok next hits adj)).weaken ?_
  change ∀ {a}, Within (plus (some cost) x.gas) a → Within (plus g x.gas) a
  cases g with
  | none => exact fun _ => True.intro
  | some g => cases x.gas with
    | none => exact fun _ => True.intro
    | some b => exact fun h => Nat.le_trans h (Nat.add_le_add_right le b)

theorem Block.Valid.before {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid cd allowed t a r st dst) (run : ∀ cd, Runs p cd s t g) :
    (x.before p g).Valid cd allowed s a r st dst :=
  ok.step (Runs.withWorld (run cd) st)

def Block.stopAt {l : Block n} (h : l.falls = none) :
    Fragment n none ⟨[], ports l.live⟩ :=
  (congrArg (fun b => Fragment n b ⟨[], ports l.live⟩) h) ▸ l.body

theorem Block.unstop {l : Block n} {h : l.falls = none} {i : Addresses (ports l.live)}
    (p : Placed (stopAt h) code pc stop i) : Placed l.body code pc stop i := by
  rcases l with ⟨_, f, _, _⟩
  cases f
  · exact p
  · contradiction

def Block.branch (width : Fin 32) (l r : Block n) (closed : l.falls = none)
    (u : Union l.live r.live) : Block (n+1) :=
  let test : Fragment (n+1) none ⟨[], n :: ports l.live⟩ :=
    .seq (.jumpi width) (.parallel .nil (.left (Cover.allRight _))) (stopAt closed)
  ⟨u.live, r.falls, .block test (.link (.right (Split.allRight _).flip) u.cover) r.body,
    plus (some 13) (worst l.gas (plus (some 1) r.gas))⟩

theorem Block.paths {l r : Block n} {w : Fin 32} {a : Targets}
    {closed : l.falls = none} {u : Union l.live r.live}
    (p : Placed (branch w l r closed u).body code pc stop (project (branch w l r closed u).live a)) :
    ∃ mid dest b, jumpTarget code b = some dest ∧ nth? code dest = some .jumpdest ∧
      Placed (.jumpi (h := n) w) code pc mid (b, ⟨⟩) ∧
      Placed l.body code mid dest (project l.live a) ∧
      Placed r.body code (dest+1) stop (project r.live a) := by
  unfold branch at p
  obtain ⟨dest, b, hit, mark, pair, right⟩ := Placed.link p
  obtain ⟨mid, test, left⟩ := Placed.parallel pair
  refine ⟨mid, dest, b, hit, mark, ?_⟩
  have e := u.route a
  unfold Union.cover at test left right
  rw [e] at test left right
  dsimp only [Sep.merge, Sep.split] at test left
  rw [passMerge, passSplit] at test left
  exact ⟨test, unstop left, right⟩

theorem Block.Valid.left {l r : Block n} {a : Targets} {z : Result}
    (ok : l.Valid cd allowed s a z st dst) (hs : s.length = n) (w : Fin 32) (closed : l.falls = none)
    (u : Union l.live r.live) :
    (branch w l r closed u).Valid cd allowed (0 :: s) a z st dst := by
  intro code pc stop p hits adj
  obtain ⟨_, _, _, _, _, test, arm, _⟩ := paths p
  have left := u.hits hits
  have path := ok arm left.1 (by rw [closed]; intro no; exact False.elim (no rfl))
  exact Finishes.prepend (test.runJumpiZero hs cd st) (path.weaken worstLeft)

theorem Block.Valid.right {l r : Block n} {a : Targets} {z : Result}
    (ok : r.Valid cd allowed s a z st dst) (hs : s.length = n) (w : Fin 32) (closed : l.falls = none)
    (u : Union l.live r.live) :
    (branch w l r closed u).Valid cd allowed (1 :: s) a z st dst := by
  intro code pc stop p hits adj
  obtain ⟨_, _, _, hit, mark, test, _, arm⟩ := paths p
  have path := test.runJumpiNonzero (allowed := allowed) hs hit (x := 1) (by decide) cd st
  have step := runDest (allowed := allowed) (s := s) mark (hs.symm ▸ arm.entry) cd st
  have right := ok arm (u.hits hits).2 adj
  exact Finishes.prepend path ((Finishes.prepend step right).weaken worstRight)

/-- If another arm refers to the handler it needs a JUMPDEST, even when
the last arm falls through. The earlier arm supplies its label import. -/
def link {l j t' : List Nat} {fall : Bool} {b' : Option Nat}
    (body : Fragment n (if fall then some h else none) ⟨[], h :: l⟩) (k : Fragment h b' ⟨[], j⟩)
    (c : Cover l j t') : Fragment n b' ⟨[], t'⟩ :=
  match fall, body with
  | false, x => .block x (.link (.right (Split.allRight _).flip) c) k
  | true, x => .seq x (.link (.right (Split.allRight _).flip) c) (.seq .jumpdest .label k)

theorem linkPaths {l j t' : List Nat} {fall : Bool} {b' : Option Nat} {i : Addresses t'}
    {body : Fragment n (if fall then some h else none) ⟨[], h :: l⟩} {k : Fragment h b' ⟨[], j⟩}
    {c : Cover l j t'} (p : Placed (link body k c) code pc stop i) :
    ∃ mid a, jumpTarget code a = some mid ∧ nth? code mid = some .jumpdest ∧
      Placed body code pc mid (a, (c.split i).1) ∧
      Placed k code (mid+1) stop (c.split i).2 := by
  cases fall
  · obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.link p
    dsimp only [Sep.merge] at left
    rw [passMerge] at left
    exact ⟨mid, b, hit, mark, left, right⟩
  · obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.seqLink p
    dsimp only [Sep.merge] at left
    rw [passMerge] at left
    exact ⟨mid, b, hit, mark, left, right⟩

def Block.bind {l : List (Option Nat)} {fall : Bool}
    (body : Fragment n (if fall then some h else none) ⟨[], h :: ports l⟩)
    (gas : Option Nat) (k : Block h) (u : Union l k.live) : Block n :=
  ⟨u.live, k.falls, link (fall := fall) body k.body u.cover, plus gas (plus (some 1) k.gas)⟩

def Block.inlineAt {l : List (Option Nat)} (body : Fragment n (some h) ⟨[], ports l⟩)
    (gas : Option Nat) (k : Block h) (u : Union l k.live) : Block n :=
  ⟨u.live, k.falls, .seq body (.parallel .nil u.cover) k.body, plus gas k.gas⟩

private theorem instruction_lt {i : Nat} {o : Opcode}
    (hop : nth? code i = some o) : i < code.length := by
  induction code generalizing i with
  | nil => cases hop
  | cons _ _ ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih hop)

private theorem next_pc {x y : Machine}
    (step : x.step cd code = some (.next y)) : y.pc ≤ code.length := by
  obtain ⟨op,_,here,exec,hb⟩ := Machine.step_eq_some step
  obtain ⟨rfl,_⟩ := Machine.bounded_next hb
  have bound := instruction_lt here
  cases op with
  | stop => cases exec
  | ret | revert => rw [Machine.exec] at exec; split at exec <;> cases exec
  | jump =>
    obtain ⟨_,_,_,_,hit,e⟩ := Machine.jump_eq_some exec
    cases e
    exact Nat.le_of_lt (instruction_lt (jumpTarget_spec hit).2)
  | jumpi =>
    obtain ⟨_,_,_,_,e⟩ := Machine.jumpi_eq_some exec
    rcases e with ⟨_,e⟩ | ⟨_,_,hit,e⟩ <;> cases e
    · exact bound
    · exact Nat.le_of_lt (instruction_lt (jumpTarget_spec hit).2)
  | push0 | push | pushSymbol | jumpdest | codesize | selfbalance => cases exec; exact bound
  | host op =>
    rw [Machine.exec] at exec
    cases h : Machine.interact cd x op <;> rw [h] at exec <;> cases exec
    unfold Machine.interact at h
    split at h
    all_goals try split at h
    all_goals try cases e : x.world.session <;> rw [e] at h
    all_goals cases h
    all_goals exact bound
  | plain o =>
    rw [Machine.exec] at exec
    cases h : o.eval cd x.stack <;> rw [h] at exec <;> cases exec
    exact bound
  | swap i =>
    rw [Machine.exec] at exec
    cases h : exchange x.stack i.val <;> rw [h] at exec <;> cases exec
    exact bound
  | dup i =>
    rw [Machine.exec] at exec
    cases h : nth? x.stack i.val <;> rw [h] at exec <;> cases exec
    exact bound
  | sload | mload | mstore | sstore | keccak256 | exp | tload | tstore | codecopy =>
    rw [Machine.exec] at exec
    split at exec <;> cases exec
    exact bound
  | log =>
    rw [Machine.exec] at exec
    split at exec
    · split at exec <;> cases exec
      exact bound
    · cases exec
    · cases exec

/-- Fall-through can reach the end of the program. No valid execution from a
placed fragment can reach an instruction index strictly beyond it. -/
theorem reachedPC {x : Machine} {post : Option Nat} {K : LabelIntf Nat}
    {f : Fragment n post K} {i : Addresses K.imp}
    (p : Placed f code pc stop i)
    (run : Machine.ReachesIn cd code allowed ⟨pc,s,st⟩ g x) : x.pc ≤ code.length := by
  have preservation {a b : Machine} {cost : Nat}
      (r : Machine.ReachesIn cd code allowed a cost b) : a.pc ≤ code.length → b.pc ≤ code.length := by
    induction r with
    | refl => exact fun h => h
    | step step _ _ ih => exact fun _ => ih (next_pc step)
  apply preservation run
  obtain ⟨_,before,out,_,eq,start,_,_⟩ := p
  change pc ≤ code.length
  rw [eq,start]
  have prefixBound (xs ys : List Opcode) : xs.length ≤ (xs ++ ys).length := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons _ _ ih => exact Nat.succ_le_succ ih
  exact prefixBound _ _

/-- A link either transfers the entire result stack into the handler, or
passes through the original result (including a revert) unchanged. -/
def Links (x : Block n) (k : Block h) (y : Block n) : Prop :=
  ∀ {code pc stop} {a : Targets}, Placed y.body code pc stop (project y.live a) →
    Hits code y.live a → (y.falls ≠ none → (a 0).2 = stop) →
    ∃ (b : Nat × Nat) (mid : Nat), Placed x.body code pc mid (project x.live (pushTarget b a)) ∧
      Hits code x.live (pushTarget b a) ∧ (x.falls ≠ none → b.2 = mid) ∧
      (∀ {g}, Within x.gas g → Within y.gas g) ∧
      (b.2 ≤ code.length → ∃ start, Placed k.body code start stop (project k.live a) ∧ Hits code k.live a ∧
        (k.falls ≠ none → (a 0).2 = stop) ∧
        (∀ {s : List Nat}, s.length = h → ∀ cd st allowed,
          ∃ g, Machine.ReachesIn cd code allowed ⟨b.2,s,st⟩ g ⟨start,s,st⟩) ∧
        ∀ {cd allowed st} {s : List Nat} {r dst g}, s.length = h → Within x.gas g →
        Finishes cd code allowed ⟨start,s,st⟩ k.gas r dst →
        ∃ bound, Finishes cd code allowed ⟨b.2,s,st⟩ bound r dst ∧
          ∀ {a}, Within bound a → Within y.gas (g+a))

theorem Block.bindValid {l : List (Option Nat)} {fall : Bool}
    {body : Fragment n (if fall then some h else none) ⟨[], h :: ports l⟩}
    {gas : Option Nat} {k : Block h} (u : Union l k.live) :
    Links ⟨some h :: l, if fall then some h else none, body, gas⟩ k
      (bind (fall := fall) body gas k u) := by
  intro code pc stop a p hits adj
  unfold bind at p
  obtain ⟨mid, b, hit, mark, left, right⟩ := linkPaths (fall := fall) p
  unfold Union.cover at left right
  rw [u.route a] at left right
  obtain ⟨hl, hr⟩ := u.hits hits
  refine ⟨(b,mid), mid, left, ⟨hit, hl⟩, fun _ => rfl, fun le => skipBound le, fun _ =>
    ⟨_, right, hr, adj, fun len cd st _ =>
      ⟨1,runDest mark (len.symm ▸ right.entry) cd st⟩, ?_⟩⟩
  intro cd allowed st s r dst g len le next
  have step := runDest (allowed := allowed) (s := s) mark (len.symm ▸ right.entry) cd st
  exact ⟨_, Finishes.prepend step next, fun h => addBound le h⟩

theorem Block.inlineValid {l : List (Option Nat)}
    {body : Fragment n (some h) ⟨[], ports l⟩} {gas : Option Nat} {k : Block h}
    (u : Union l k.live) :
    Links ⟨none :: l, some h, body, gas⟩ k (inlineAt body gas k u) := by
  intro code pc stop a p hits adj
  unfold inlineAt at p
  obtain ⟨mid, left, right⟩ := Placed.parallel p
  unfold Union.cover at left right
  rw [u.route a] at left right
  obtain ⟨hl, hr⟩ := u.hits hits
  refine ⟨(0,mid), mid, left, hl, fun _ => rfl, fun le => skipBound le, fun _ =>
    ⟨_, right, hr, adj, fun _ _ _ _ => ⟨0,.refl _⟩, ?_⟩⟩
  intro cd allowed st s r dst g _ le next
  exact ⟨_, next, fun h => addBound le h⟩

/-- There is no predecessor of the local label. Dropping the dead import
leaves the placed body unmodified, even when the body has outer imports. -/
def Bypasses (x y : Block n) : Prop :=
  ∀ {code pc stop} {a : Targets}, Placed y.body code pc stop (project y.live a) →
    Hits code y.live a →
    let t := pushTarget (0,code.length+1) a
    Placed x.body code pc stop (project x.live t) ∧ Hits code x.live t ∧
      x.falls = none ∧ x.gas = y.gas

def Block.bypass (x : Block n) : Option {y // Bypasses x y} := by
  rcases x with ⟨l,f,body,gas⟩
  cases f with
  | some => exact none
  | none =>
    cases l with
    | nil => exact some ⟨⟨[],none,body,gas⟩,fun p h => ⟨p,h,rfl,rfl⟩⟩
    | cons i l =>
      cases i with
      | some => exact none
      | none => exact some ⟨⟨l,none,body,gas⟩,fun p h => ⟨p,h,rfl,rfl⟩⟩

theorem Bypasses.links {x y : Block n} (ok : Bypasses x y) (k : Block h) : Links x k y := by
  intro code pc stop a p hits _
  obtain ⟨left,hl,fall,gas⟩ := ok p hits
  exact ⟨(0,code.length+1), stop, left, hl, fun h => False.elim (h fall),
    fun h => gas ▸ h, fun h => False.elim (Nat.not_succ_le_self _ h)⟩

/-- A body that neither imports nor falls through to the head needs no
handler code. Its proof uses the unreachable index one past the end. -/
def connect (x : Block n) (k : Block h) : Option {y // Links x k y} := by
  rcases x with ⟨live, fall, body, gas⟩
  cases live with
  | nil =>
    cases fall with
    | none =>
      exact some ⟨⟨[],none,body,gas⟩, Bypasses.links
        (fun p h => ⟨p,h,rfl,rfl⟩) k⟩
    | some _ => exact none
  | cons a l =>
    cases a with
    | some i =>
      refine (unite l k.live).bind ?_
      intro u
      by_cases hi : i = h
      · subst i
        cases fall with
        | none => exact some ⟨_, Block.bindValid (body := body) (gas := gas) (fall := false) u⟩
        | some j =>
          by_cases hj : j = h
          · subst j; exact some ⟨_, Block.bindValid (body := body) (gas := gas) (fall := true) u⟩
          · exact none
      · exact none
    | none =>
      cases fall with
      | none =>
        exact some ⟨⟨l,none,body,gas⟩, Bypasses.links (x := ⟨none :: l,none,body,gas⟩) (y := ⟨l,none,body,gas⟩)
          (fun p h => ⟨p,h,rfl,rfl⟩) k⟩
      | some j =>
        refine (unite l k.live).bind ?_
        intro u
        by_cases hj : j = h
        · subst j; exact some ⟨_, Block.inlineValid (l := l) (body := body) (gas := gas) u⟩
        · exact none

end Sonatina.Typed.Lower
