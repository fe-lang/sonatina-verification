import Backend.Evm.Steps
import Sonatina.Sequent.Fuel

/-!
# Compiling sequents to co-contextual bytecode

The input stack follows the order of occurrences in the source context.
A cut brings the selected argument to the top. A join binds the first
exit of its body to a single emitted handler. The remaining exits keep
their original destinations. Each recursive result contains typed code,
an optional gas bound and an erased proof about that code in any enclosing layout.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b

namespace Sonatina.Typed.Lower

open Prelude Sonatina.Binding Sonatina.Sequent

abbrev V {B : Type u} (_ : B) := Nat

set_option backward.match.sparseCases false in
/-- The one-slot fragment admits base words, unit and Boolean sums.
Check the input ABI and each introduction of a new value shape. -/
def singleSlot {B : Type u} : Ty B → Bool
  | .base _ | .one | .sum .one .one => true
  | _ => false

/-- A total projection for stating the stack invariant on arbitrary
syntax. The ABI, primitive results and individual pair components must
fit one slot. A pair operand uses two slots at the primitive boundary. -/
def pack {B : Type u} (A : Ty B) : Val V A → Nat :=
  match A with
  | .zero => PEmpty.elim
  | .base _ => id
  | .one => fun _ => 0
  | .sum _ _ => Sum.elim (fun _ => 0) (fun _ => 1)
  | .tensor _ _ => fun _ => 0

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}

/-- Primitive selection at a given live stack height. The operation must
implement its interpretation on every argument and preserve the entire tail. -/
structure Unary (ops : PureOp L V) (op : L.Pure A B) (h : Nat) where
  code : Closed (h+1) (h+1)
  gas : Nat
  sound : ∀ (cd : CallData) (x : Val V A) (s : List Nat), s.length = h →
    Runs code cd (pack A x :: s) (pack B (ops op x) :: s) gas

abbrev Compiler (ops : PureOp L V) :=
  {A B : Ty L.Base} → (op : L.Pure A B) → (h : Nat) → Option (Unary ops op h)

/-! ## Interfaces of primitive instructions -/

/-- The change relation composes through sequencing. For empty effects it
is literal equality, which lets the pure API preserve arbitrary functions
without appealing to function extensionality. Allowed bounds all accesses
during a successful request. Later permissions must be included in the
initial permissions, even when a request changes the resource. -/
structure Runtime (L : Sig) (R : Type r) (E : Type err) where
  machine : Container.Machine (Eff L V) R E
  Refines : R → Storage → Prop
  Change : R → R → Storage → Storage → Prop
  Reverts : E → Prop
  Allowed : R → Access → Prop
  allowedMono : ∀ {s t a b}, Change s t a b → ∀ q, Allowed t q → Allowed s q
  refl : ∀ {s st}, Change s s st st
  trans : ∀ {s t u a b c}, Change s t a b → Change t u b c → Change s u a c

variable {R : Type r} {E : Type err} {rt : Runtime L R E}

/-- Conditions for extending a successful local run to a disjoint caller
frame. Unrepresented slots may also be protected by Untouched. -/
structure Framing (rt : Runtime L R E) [PRSA R] (Bad : E → Type b) where
  revertsSafe : ∀ e, rt.Reverts e → Bad e → False
  locality : rt.machine.Local Bad
  Untouched : R → Nat → Prop
  restrict : ∀ {s f t st}, PRSA.Sep s f t → rt.Refines t st → rt.Refines s st
  preserves : ∀ {s s' st st'}, rt.Change s s' st st' → ∀ j, Untouched s j → st' j = st j
  rejoin : ∀ {s s' f t t' st st'}, PRSA.Sep s f t → PRSA.Sep s' f t' →
    rt.Refines t st → rt.Refines s' st' → rt.Change s s' st st' → rt.Refines t' st'

/-- A flat operand leaves the leftmost word on top of the stack. -/
inductive Flat {S : Type u} : Ty S → Type u where
  | word {A} : Flat A
  | unit : Flat .one
  | pair {A B} : Flat A → Flat B → Flat (.tensor A B)

def Flat.width {S : Type u} : {A : Ty S} → Flat A → Nat
  | _, .word => 1
  | _, .unit => 0
  | _, .pair a b => b.width + a.width

def Flat.push {S : Type u} : {A : Ty S} → Flat A → Val V A → List Nat → List Nat
  | A, .word, v, s => pack A v :: s
  | _, .unit, _, s => s
  | _, .pair a b, v, s => a.push v.1 (b.push v.2 s)

set_option backward.match.sparseCases false in
private def layoutOf {S : Type u} : (A : Ty S) → Flat A
  | .tensor _ _ => .pair .word .word
  | _ => .word

private abbrev arity {S : Type u} (A : Ty S) := (layoutOf A).width
private abbrev slots {S : Type u} (A : Ty S) (x : Val V A) := (layoutOf A).push x []

private theorem slots_length {S : Type u} (A : Ty S) (x : Val V A) :
    (slots A x).length = arity A := by cases A <;> rfl

private theorem Flat.pushLength {S : Type u} : {A : Ty S} → (l : Flat A) → (x : Val V A) →
    (s : List Nat) → (l.push x s).length = s.length + l.width
  | _, .word, _, _ => rfl
  | _, .unit, _, _ => rfl
  | _, .pair a b, x, s => by
    change (a.push x.1 (b.push x.2 s)).length = s.length + (b.width + a.width)
    rw [a.pushLength, b.pushLength, Nat.add_assoc]

structure PureCode (ops : PureOp L V) (op : L.Pure A B) (h : Nat) where
  args : Flat A
  code : Closed (h + args.width) (h+1)
  gas : Nat
  sound : ∀ (cd : CallData) (x : Val V A) (s : List Nat), s.length = h →
    Runs code cd (args.push x s) (pack B (ops op x) :: s) gas

abbrev PureCompiler (ops : PureOp L V) :=
  {A B : Ty L.Base} → (op : L.Pure A B) → (h : Nat) → Option (PureCode ops op h)

/-- A returning primitive implements the source reply and change to the
sent state at every placement and stack tail. This storage ABI requires
entry memory and empty logs at each primitive boundary. -/
def Returns (rt : Runtime L R E) (op : L.Eff A B) (h : Nat) (args : Flat A) (reply : Flat B)
    (code : Closed (h + args.width) (h + reply.width)) (gas : Nat) : Prop :=
  ∀ (x : Val V A) {sent y sent' st},
    rt.machine (⟨op, x⟩, sent) = .inr (y, sent') → rt.Refines sent st →
    ∃ st', rt.Refines sent' st' ∧ rt.Change sent sent' st st' ∧
      ∀ (cd : CallData) (s : List Nat), s.length = h →
        RunsWith code cd (rt.Allowed sent) (args.push x s) (World.entry st)
          (reply.push y s) (World.entry st') gas

/-- Returning code must exclude clean stops. A zero reply discharges
the continuation by impossibility and emits a terminal revert. -/
inductive Reply (rt : Runtime L R E) {A : Ty L.Base} (args : Flat A) (h : Nat) :
    {B : Ty L.Base} → L.Eff A B → Type (max u e) where
  | returning {B} {op : L.Eff A B} (reply : Flat B)
      (code : Closed (h + args.width) (h + reply.width)) (gas : Nat)
      (sound : Returns rt op h args reply code gas)
      (never : ∀ x sent e, rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e → False) :
      Reply rt args h op
  | zero {op : L.Eff A .zero} : Reply rt args h op

structure EffectCode (rt : Runtime L R E) (op : L.Eff A B) (h : Nat) where
  args : Flat A
  reply : Reply rt args h op

abbrev EffectCompiler (rt : Runtime L R E) :=
  {A B : Ty L.Base} → (op : L.Eff A B) → (h : Nat) → Option (EffectCode rt op h)

/-! ## Live exits

A live exit records its exact stack height. An unused exit still
counts as an exit occurrence. Only two uses of the *same* occurrence
contract. The last, external return is inlined at every use. -/

/-- A live occurrence carries the emitted byte offset and its instruction
index. A fall-through edge needs only the index. -/
private abbrev Targets := Nat → Nat × Nat

private def ports : List (Option Nat) → List Nat
  | [] => []
  | some h :: m => h :: ports m
  | none :: m => ports m

private def project : (m : List (Option Nat)) → Targets → Addresses (ports m)
  | [], _ => ⟨⟩
  | some _ :: m, t => ((t 0).1, project m (fun n => t (n+1)))
  | none :: m, t => project m (fun n => t (n+1))

private def Hits (code : List Opcode) : List (Option Nat) → Targets → Prop
  | [], _ => True
  | some _ :: m, t => jumpTarget code (t 0).1 = some (t 0).2 ∧ Hits code m (fun n => t (n+1))
  | none :: m, t => Hits code m (fun n => t (n+1))

/-- Cover stores its three list indices. Retain the computed suffixes so
each constructor can share them instead of traversing the masks again. -/
private structure Wires (X Y Z : List Nat) where
  xs : List Nat
  ys : List Nat
  zs : List Nat
  witness : Cover xs ys zs
  hx : xs = X
  hy : ys = Y
  hz : zs = Z

namespace Wires

variable {X Y Z : List Nat}

private def get (w : Wires X Y Z) : Cover X Y Z := by
  rcases w with ⟨_, _, _, c, rfl, rfl, rfl⟩
  exact c

private def both (w : Wires X Y Z) (h : Nat) : Wires (h :: X) (h :: Y) (h :: Z) :=
  ⟨h :: w.xs, h :: w.ys, h :: w.zs, .both w.witness,
    congrArg (h :: ·) w.hx, congrArg (h :: ·) w.hy, congrArg (h :: ·) w.hz⟩

private theorem get_both (w : Wires X Y Z) (h : Nat) :
    (w.both h).get = Cover.both w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

private def left (w : Wires X Y Z) (h : Nat) : Wires (h :: X) Y (h :: Z) :=
  ⟨h :: w.xs, w.ys, h :: w.zs, .left w.witness,
    congrArg (h :: ·) w.hx, w.hy, congrArg (h :: ·) w.hz⟩

private theorem get_left (w : Wires X Y Z) (h : Nat) :
    (w.left h).get = Cover.left w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

private def right (w : Wires X Y Z) (h : Nat) : Wires X (h :: Y) (h :: Z) :=
  ⟨w.xs, h :: w.ys, h :: w.zs, .right w.witness,
    w.hx, congrArg (h :: ·) w.hy, congrArg (h :: ·) w.hz⟩

private theorem get_right (w : Wires X Y Z) (h : Nat) :
    (w.right h).get = Cover.right w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

end Wires

private structure Union (x y : List (Option Nat)) where
  live : List (Option Nat)
  wires : Wires (ports x) (ports y) (ports live)
  route : ∀ t, wires.get.split (project live t) = (project x t, project y t)
  hits : ∀ {code t}, Hits code live t → Hits code x t ∧ Hits code y t

private def Union.cover {x y : List (Option Nat)} (u : Union x y) := u.wires.get

private def shared {x y : List (Option Nat)} (h : Nat) (tail : Option (Union x y)) :
    Option (Union (some h :: x) (some h :: y)) := do
    let u ← tail
    return ⟨some h :: u.live, u.wires.both h, fun t => by
        dsimp only [ports]
        rw [Wires.get_both u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (((t 0).1, p.1), (t 0).1, p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨⟨h.1, (u.hits h.2).1⟩, h.1, (u.hits h.2).2⟩⟩

private def unite : (x y : List (Option Nat)) → Option (Union x y)
  | [], y =>
    let p := ports y
    some ⟨y, ⟨[], p, p, Cover.allRight p, rfl, rfl, rfl⟩,
      fun _ => passSplit _, fun h => ⟨True.intro, h⟩⟩
  | b :: x, [] =>
    let p := ports (b :: x)
    some ⟨b :: x, ⟨p, [], p, (Cover.allRight p).flip, rfl, rfl, rfl⟩, fun t => by
        exact (Cover.splitFlip (F := fun _ => Nat) _ (project (b :: x) t)).trans
          (congrArg Prod.swap (passSplit _)), fun h => ⟨h, True.intro⟩⟩
  | some h :: x, some g :: y =>
    match decEq h g with
    | .isFalse _ => none
    | .isTrue eq => by
      subst g
      exact shared h (unite x y)
  | some h :: x, none :: y => do
    let u ← unite x y
    return ⟨some h :: u.live, u.wires.left h, fun t => by
        dsimp only [ports]
        rw [Wires.get_left u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (((t 0).1, p.1), p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨⟨h.1, (u.hits h.2).1⟩, (u.hits h.2).2⟩⟩
  | none :: x, some h :: y => do
    let u ← unite x y
    return ⟨some h :: u.live, u.wires.right h, fun t => by
        dsimp only [ports]
        rw [Wires.get_right u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (p.1, (t 0).1, p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨(u.hits h.2).1, h.1, (u.hits h.2).2⟩⟩
  | none :: x, none :: y => do
    let u ← unite x y
    return ⟨none :: u.live, u.wires, fun t => u.route (fun n => t (n+1)),
      fun h => u.hits h⟩

/-- Iteration has a concrete cost for every finite run but no static cap. -/
def Within : Option Nat → Nat → Prop
  | some b, g => g ≤ b
  | none, _ => True

set_option backward.match.sparseCases false in
private def plus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

set_option backward.match.sparseCases false in
private def worst : Option Nat → Option Nat → Option Nat
  | some a, some b => some (Nat.max a b)
  | _, _ => none

private theorem addBound {x y : Option Nat} {g h : Nat}
    (l : Within x g) (r : Within y h) : Within (plus x y) (g+h) := by
  cases x <;> cases y <;> first | exact True.intro | exact Nat.add_le_add l r

private theorem skipBound {x y : Option Nat} {g : Nat}
    (l : Within x g) : Within (plus x y) g := by
  cases x <;> cases y <;> first | exact True.intro | exact Nat.le_trans l (Nat.le_add_right _ _)

private theorem worstLeft {x y : Option Nat} {g : Nat}
    (l : Within x g) : Within (worst x y) g := by
  cases x <;> cases y <;> try exact True.intro
  rename_i a b
  change g ≤ if a ≤ b then b else a
  split
  · exact Nat.le_trans l (by assumption)
  · exact l

private theorem worstRight {x y : Option Nat} {g : Nat}
    (l : Within y g) : Within (worst x y) g := by
  cases x <;> cases y <;> try exact True.intro
  rename_i a b
  change g ≤ if a ≤ b then b else a
  split
  · exact l
  · exact Nat.le_trans l (Nat.le_of_not_le (by assumption))

private inductive Result where
  | ret (word : Nat)
  | jump (dest : Nat) (stack : List Nat)
  | abort

private def exit {S : Type u} : {D : Ctx S} → Targets → ExitVal V D → Result
  | [], _, z => nomatch z
  | [a], _, z => .ret (pack a (ExitVal.get z))
  | a :: b :: d, t, z =>
    Sum.elim (fun v => .jump (t 0).2 (slots a v)) (exit (D := b :: d) (fun n => t (n+1))) z

private def pushTarget (a : Nat × Nat) (t : Targets) : Targets
  | 0 => a
  | n+1 => t n

private def Finishes (cd : CallData) (code : List Opcode) (allowed : Access → Prop) (m : Machine)
    (bound : Option Nat) (r : Result) (final : Storage) : Prop :=
  ∃ g, Within bound g ∧ match r with
    | .ret x => Machine.EndsIn cd code allowed m g (.returned (beBytes 32 x) final [])
    | .jump k xs => Machine.ReachesIn cd code allowed m g ⟨k, xs, World.entry final⟩
    | .abort => Machine.EndsIn cd code allowed m g (.reverted [])

variable {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : Storage} {s t : List Nat} {r : Result}

private theorem Finishes.prepend
    (path : Machine.ReachesIn cd code allowed ⟨pc,s,World.entry st⟩ g ⟨stop,t,World.entry midSt⟩)
    (done : Finishes cd code allowed ⟨stop,t,World.entry midSt⟩ b r dst) :
    Finishes cd code allowed ⟨pc,s,World.entry st⟩ (plus (some g) b) r dst := by
  cases r <;> obtain ⟨a, le, run⟩ := done <;>
    refine ⟨g+a, addBound (x := some g) (Nat.le_refl _) le, ?_⟩
  · exact path.ends run
  · exact path.trans run
  · exact path.ends run

private theorem Finishes.weaken {a : Option Nat} {state : Machine}
    (done : Finishes cd code allowed state b r dst) (le : ∀ {g}, Within b g → Within a g) :
    Finishes cd code allowed state a r dst := by
  obtain ⟨g, h, run⟩ := done
  exact ⟨g, le h, run⟩

private theorem Finishes.mono {state : Machine} {more : Access → Prop}
    (done : Finishes cd code allowed state b r dst) (incl : ∀ j, allowed j → more j) :
    Finishes cd code more state b r dst := by
  cases r <;> obtain ⟨g, h, run⟩ := done <;> exact ⟨g, h, run.mono incl⟩

private structure Block (n : Nat) where
  live : List (Option Nat)
  falls : Option Nat
  body : Fragment n falls ⟨[], ports live⟩
  gas : Option Nat

private def Block.Valid (x : Block n) (allowed : Access → Prop) (s : List Nat)
    (t : Targets) (r : Result) (st final : Storage) : Prop :=
  ∀ {code pc stop}, Placed x.body code pc stop (project x.live t) →
    Hits code x.live t → (x.falls ≠ none → (t 0).2 = stop) →
    ∀ (cd : CallData), Finishes cd code allowed ⟨pc,s,World.entry st⟩ x.gas r final

private theorem Block.Valid.mono {x : Block n} {a : Targets} {more : Access → Prop}
    (ok : x.Valid allowed s a r st dst) (incl : ∀ j, allowed j → more j) :
    x.Valid more s a r st dst := by
  intro code pc stop p hits adj cd
  exact (ok p hits adj cd).mono incl

private def Block.before (p : Closed m n) (g : Nat) (x : Block n) : Block m :=
  ⟨x.live, x.falls, p.before x.body, plus (some g) x.gas⟩

private theorem Block.Valid.step {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid allowed t a r midSt dst)
    (run : ∀ cd, RunsWith p cd allowed s (World.entry st) t (World.entry midSt) g) :
    (x.before p g).Valid allowed s a r st dst := by
  intro code pc stop atPc hits adj cd
  obtain ⟨_, first, next⟩ := Placed.before atPc
  obtain ⟨cost, le, path⟩ := run cd first
  refine (Finishes.prepend path (ok next hits adj cd)).weaken ?_
  change ∀ {a}, Within (plus (some cost) x.gas) a → Within (plus (some g) x.gas) a
  cases x.gas with
  | none => exact fun _ => True.intro
  | some b => exact fun h => Nat.le_trans h (Nat.add_le_add_right le b)

private theorem Block.Valid.before {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid allowed t a r st dst) (run : ∀ cd, Runs p cd s t g) :
    (x.before p g).Valid allowed s a r st dst :=
  ok.step (fun cd => Runs.withWorld (run cd) (World.entry st))

private def Block.stopAt {l : Block n} (h : l.falls = none) :
    Fragment n none ⟨[], ports l.live⟩ :=
  (congrArg (fun b => Fragment n b ⟨[], ports l.live⟩) h) ▸ l.body

private theorem Block.unstop {l : Block n} {h : l.falls = none} {i : Addresses (ports l.live)}
    (p : Placed (stopAt h) code pc stop i) : Placed l.body code pc stop i := by
  rcases l with ⟨_, f, _, _⟩
  cases f
  · exact p
  · contradiction

private def Block.branch (width : Fin 32) (l r : Block n) (closed : l.falls = none)
    (u : Union l.live r.live) : Block (n+1) :=
  let test : Fragment (n+1) none ⟨[], n :: ports l.live⟩ :=
    .seq (.jumpi width) (.parallel .nil (.left (Cover.allRight _))) (stopAt closed)
  ⟨u.live, r.falls, .block test (.link (.right (Split.allRight _).flip) u.cover) r.body,
    plus (some 13) (worst l.gas (plus (some 1) r.gas))⟩

private theorem Block.paths {l r : Block n} {w : Fin 32} {a : Targets}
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
  dsimp only [Split.merge, Cover.split] at test left
  rw [passMerge, passSplit] at test left
  exact ⟨test, unstop left, right⟩

private theorem Block.Valid.left {l r : Block n} {a : Targets} {z : Result}
    (ok : l.Valid allowed s a z st dst) (hs : s.length = n) (w : Fin 32) (closed : l.falls = none)
    (u : Union l.live r.live) :
    (branch w l r closed u).Valid allowed (0 :: s) a z st dst := by
  intro code pc stop p hits adj cd
  obtain ⟨_, _, _, _, _, test, arm, _⟩ := paths p
  have left := u.hits hits
  have path := ok arm left.1 (by rw [closed]; intro no; exact False.elim (no rfl)) cd
  exact Finishes.prepend (test.runJumpiZero hs cd (World.entry st)) (path.weaken worstLeft)

private theorem Block.Valid.right {l r : Block n} {a : Targets} {z : Result}
    (ok : r.Valid allowed s a z st dst) (hs : s.length = n) (w : Fin 32) (closed : l.falls = none)
    (u : Union l.live r.live) :
    (branch w l r closed u).Valid allowed (1 :: s) a z st dst := by
  intro code pc stop p hits adj cd
  obtain ⟨_, _, _, hit, mark, test, _, arm⟩ := paths p
  have path := test.runJumpiNonzero (allowed := allowed) hs hit (x := 1) (by decide) cd (World.entry st)
  have step := runDest (allowed := allowed) (s := s) mark (hs.symm ▸ arm.entry) cd (World.entry st)
  have right := ok arm (u.hits hits).2 adj cd
  exact Finishes.prepend path ((Finishes.prepend step right).weaken worstRight)

/-- If another arm refers to the handler it needs a JUMPDEST, even when
the last arm falls through. The earlier arm supplies its label import. -/
private def link {l j t' : List Nat} {fall : Bool} {b' : Option Nat}
    (body : Fragment n (if fall then some h else none) ⟨[], h :: l⟩) (k : Fragment h b' ⟨[], j⟩)
    (c : Cover l j t') : Fragment n b' ⟨[], t'⟩ :=
  match fall, body with
  | false, x => .block x (.link (.right (Split.allRight _).flip) c) k
  | true, x => .seq x (.link (.right (Split.allRight _).flip) c) (.seq .jumpdest .label k)

private theorem linkPaths {l j t' : List Nat} {fall : Bool} {b' : Option Nat} {i : Addresses t'}
    {body : Fragment n (if fall then some h else none) ⟨[], h :: l⟩} {k : Fragment h b' ⟨[], j⟩}
    {c : Cover l j t'} (p : Placed (link body k c) code pc stop i) :
    ∃ mid a, jumpTarget code a = some mid ∧ nth? code mid = some .jumpdest ∧
      Placed body code pc mid (a, (c.split i).1) ∧
      Placed k code (mid+1) stop (c.split i).2 := by
  cases fall
  · obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.link p
    dsimp only [Split.merge] at left
    rw [passMerge] at left
    exact ⟨mid, b, hit, mark, left, right⟩
  · obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.seqLink p
    dsimp only [Split.merge] at left
    rw [passMerge] at left
    exact ⟨mid, b, hit, mark, left, right⟩

private def Block.bind {l : List (Option Nat)} {fall : Bool}
    (body : Fragment n (if fall then some h else none) ⟨[], h :: ports l⟩)
    (gas : Option Nat) (k : Block h) (u : Union l k.live) : Block n :=
  ⟨u.live, k.falls, link (fall := fall) body k.body u.cover, plus gas (plus (some 1) k.gas)⟩

private def Block.inlineAt {l : List (Option Nat)} (body : Fragment n (some h) ⟨[], ports l⟩)
    (gas : Option Nat) (k : Block h) (u : Union l k.live) : Block n :=
  ⟨u.live, k.falls, .seq body (.parallel .nil u.cover) k.body, plus gas k.gas⟩

/-- A link either transfers the entire result stack into the handler, or
passes through the original result (including a revert) unchanged. -/
private def Links (x : Block n) (k : Block h) (y : Block n) : Prop :=
  ∀ {code pc stop} {a : Targets}, Placed y.body code pc stop (project y.live a) →
    Hits code y.live a → (y.falls ≠ none → (a 0).2 = stop) →
    ∃ (b : Nat × Nat) (mid : Nat), Placed x.body code pc mid (project x.live (pushTarget b a)) ∧
      Hits code x.live (pushTarget b a) ∧ b.2 = mid ∧
      (∀ {g}, Within x.gas g → Within y.gas g) ∧
      ∀ {cd allowed st} {s : List Nat} {r dst g}, s.length = h → Within x.gas g →
        k.Valid allowed s a r st dst →
        ∃ bound, Finishes cd code allowed ⟨mid,s,World.entry st⟩ bound r dst ∧
          ∀ {a}, Within bound a → Within y.gas (g+a)

private theorem Block.bindValid {l : List (Option Nat)} {fall : Bool}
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
  refine ⟨(b,mid), mid, left, ⟨hit, hl⟩, rfl, fun le => skipBound le, ?_⟩
  intro cd allowed st s r dst g len le next
  have step := runDest (allowed := allowed) (s := s) mark (len.symm ▸ right.entry) cd (World.entry st)
  exact ⟨_, Finishes.prepend step (next right hr adj cd), fun h => addBound le h⟩

private theorem Block.inlineValid {l : List (Option Nat)}
    {body : Fragment n (some h) ⟨[], ports l⟩} {gas : Option Nat} {k : Block h}
    (u : Union l k.live) :
    Links ⟨none :: l, some h, body, gas⟩ k (inlineAt body gas k u) := by
  intro code pc stop a p hits adj
  unfold inlineAt at p
  obtain ⟨mid, left, right⟩ := Placed.parallel p
  unfold Union.cover at left right
  rw [u.route a] at left right
  obtain ⟨hl, hr⟩ := u.hits hits
  refine ⟨(0,mid), mid, left, hl, rfl, fun le => skipBound le, ?_⟩
  intro cd allowed st s r dst g _ le next
  exact ⟨_, next right hr adj cd, fun h => addBound le h⟩

/-- Check the jump import and the fall-through height independently. -/
private def connect (x : Block n) (k : Block h) : Option {y // Links x k y} := by
  rcases x with ⟨live, fall, body, gas⟩
  cases live with
  | nil => exact none
  | cons a l =>
    refine (unite l k.live).bind ?_
    intro u
    cases a with
    | some i =>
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
      | none => exact none
      | some j =>
        by_cases hj : j = h
        · subst j; exact some ⟨_, Block.inlineValid (l := l) (body := body) (gas := gas) u⟩
        · exact none

/-! ## Simulation at open exits -/

def stack {S : Type u} {Γ : Ctx S} (ρ : Env V Γ) : List Nat :=
  words (All.map pack ρ)

private theorem height {S : Type u} {Γ : Ctx S} (ρ : Env V Γ) : (stack ρ).length = Γ.length :=
  words_length _

private abbrev Tree (_rt : Runtime L R E) (D : Ctx L.Base) :=
  Relational.Comp R E (ExitVal V D)

private def good (rt : Runtime L R E) {X : Type} : Relational.Out R E X → Prop
  | .inl e => rt.Reverts e
  | .inr _ => True

private def changes (rt : Runtime L R E) {X : Type} (sent : R)
    (st dst : Storage) : Relational.Out R E X → Prop
  | .inl _ => True
  | .inr (_,t) => rt.Refines t dst ∧ rt.Change sent t st dst

private theorem changes.trans {X : Type} {out : Relational.Out R E X} {sent mid : R}
    (l : rt.Change sent mid st midSt) (r : changes rt mid midSt dst out) :
    changes rt sent st dst out := by
  cases out with
  | inl => exact True.intro
  | inr => exact ⟨r.1, rt.trans l r.2⟩

private def result {S : Type u} {D : Ctx S} (a : Targets) :
    Relational.Out R E (ExitVal V D) → Result
  | .inl _ => .abort
  | .inr (z,_) => exit (D := D) a z

private def Implements (rt : Runtime L R E) (b : Block n) (s : List Nat) {D : Ctx L.Base}
    (f : Tree rt D) : Prop :=
  ∀ {sent out st}, f sent out → rt.Refines sent st → good rt out →
    ∃ dst, changes rt sent st dst out ∧
      ∀ a, b.Valid (rt.Allowed sent) s a (result (D := D) a out) st dst

private theorem Implements.pure {x : Block n} {z : ExitVal V D}
    (ok : ∀ a st allowed, x.Valid allowed s a (exit (D := D) a z) st st) :
    Implements rt x s (D := D) (Relational.ret z) := by
  intro sent out st run ref _
  cases run.down.down
  exact ⟨st, ⟨ref, rt.refl⟩, fun a => @ok a st (rt.Allowed sent)⟩

private theorem Implements.prepend {x : Block n} {f : Tree rt D}
    {p : Closed m n} (ok : Implements rt x t (D := D) f) (run : ∀ cd, Runs p cd s t g) :
    Implements rt (x.before p g) s (D := D) f := by
  intro sent out st h ref admit
  obtain ⟨st', change, done⟩ := ok h ref admit
  exact ⟨st', change, fun a => Block.Valid.before (done a) run⟩

private structure Chunk (rt : Runtime L R E) (n : Nat) (D : Ctx L.Base) {X : Type}
    (encode : X → List Nat) (f : X → Tree rt D) where
  block : Block n
  sound : ∀ x, Implements rt block (encode x) (D := D) (f x)

private abbrev Lowered (rt : Runtime L R E) (Γ D : Ctx L.Base) :=
  Chunk rt Γ.length D (stack (Γ := Γ))

private abbrev Taken (rt : Runtime L R E) (A : Ty L.Base) (Γ D : Ctx L.Base) :=
  Chunk rt (Γ.length + arity A) D (fun ρ : Env V (A :: Γ) => (layoutOf A).push ρ.1 (stack ρ.2))

private abbrev Handler (rt : Runtime L R E) (A : Ty L.Base) (D : Ctx L.Base) :=
  Chunk rt (arity A) D (slots A)

private def Chunk.resize {X : Type} {enc : X → List Nat} {f : X → Tree rt D}
    (x : Chunk rt n D enc f) (e : n = m) : Chunk rt m D enc f := e ▸ x

private def closedHandler {f : Env V [A] → Tree rt D} (x : Taken rt A [] D f) :
    Handler rt A D (fun a => f (a, ⟨⟩)) :=
  let y := x.resize (Nat.zero_add _)
  ⟨y.block, fun a => y.sound (a, ⟨⟩)⟩

private def takeHandler {f : Val V A → Tree rt D} (x : Handler rt A D f) :
    Taken rt A [] D (fun ρ => f ρ.1) :=
  let y := x.resize (Nat.zero_add _).symm
  ⟨y.block, fun ρ => y.sound ρ.1⟩

private def Chunk.prepend {f : Env V Δ → Tree rt D}
    (c : Lowered rt Δ D f) (p : Closed Γ.length Δ.length) (g : Nat) (φ : Env V Γ → Env V Δ)
    (sound : ∀ ρ cd, Runs p cd (stack ρ) (stack (φ ρ)) g) : Lowered rt Γ D (fun ρ => f (φ ρ)) :=
  ⟨c.block.before p g, fun ρ => Implements.prepend (c.sound (φ ρ)) (sound ρ)⟩

private theorem mapThin {S : Type u} : {X Y : Ctx S} → (w : Thin X Y) → (ρ : Env V Y) →
    w.select (All.map pack ρ) = All.map pack (w.select ρ)
  | _, _, .nil, _ => rfl
  | _, _, .keep w, ρ => congrArg (pack _ ρ.1, ·) (mapThin w ρ.2)
  | _, _, .skip w, ρ => mapThin w ρ.2

private theorem mapCover {S : Type u} {X Y Z : Ctx S} (w : Cover X Y Z) (ρ : Env V Z) :
    w.split (All.map pack ρ) =
      (All.map pack (w.split ρ).1, All.map pack (w.split ρ).2) := by
  apply Prod.ext
  · rw [← w.selectLeft, mapThin, w.selectLeft]
  · rw [← w.selectRight, mapThin, w.selectRight]

variable {ops : PureOp L V}

/-- Lower a producer against an already emitted continuation. The semantic
argument occurs only in the proposition, so code generation does not build
a closure computing the source function at every primitive. -/
private def Feeds (ops : PureOp L V) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (args : Flat A) (k : Block (Δ.length + args.width)) (x : Block Θ.length) : Prop :=
  ∀ (ρ : Env V Θ) allowed a z st dst,
    k.Valid allowed (args.push (p.evalVal V ops (w.split ρ).1) (stack (w.split ρ).2)) a z st dst →
    x.Valid allowed (stack ρ) a z st dst

private def variableCut (ops : PureOp L V) (w : Cover [A] Δ Θ) (k : Block (Δ.length+1)) :
    Option {x // Feeds ops .var w .word k x} := by
  cases w with
  | left w =>
    cases w.emptyLeftInv
    refine some ⟨k, ?_⟩
    intro ρ allowed a z st dst h
    have e := w.splitEmptyLeft ρ.2
    change (w.split ρ.2).2 = ρ.2 at e
    dsimp only [Cover.split, Flat.push] at h
    rw [e] at h
    exact @h
  | both w =>
    cases w.emptyLeftInv
    refine some ⟨k.before (.dup ⟨0, by decide⟩ (Nat.succ_pos _)) 3, ?_⟩
    intro ρ allowed a z st dst h
    have e := w.splitEmptyLeft ρ.2
    change (w.split ρ.2).2 = ρ.2 at e
    dsimp only [Cover.split, Flat.push] at h
    rw [e] at h
    intro _ _ _ p
    exact Block.Valid.before h (fun _ => Runs.dup (height ρ.2)) p
  | right w =>
    exact (pick w).map fun y => ⟨k.before y.code y.gas, by
      intro ρ allowed a z st dst h
      refine Block.Valid.before h ?_
      intro cd code pc stop st p
      have path := y.sound cd (All.map pack ρ) st p
      rw [mapCover _ ρ] at path
      exact path⟩

private def unitCut (ops : PureOp L V) (w : Cover [] Δ Θ) (k : Block (Δ.length+1)) :
    {x // Feeds ops .unit w .word k x} := by
  cases w.emptyLeftInv
  refine ⟨k.before .push0 2, ?_⟩
  intro ρ allowed a z st dst h
  have e := w.splitEmptyLeft ρ
  change (w.split ρ).2 = ρ at e
  rw [e] at h
  intro _ _ _ p
  exact Block.Valid.before h (fun _ => Runs.push0 (height ρ)) p

private def emptyCut (ops : PureOp L V) (w : Cover [] Δ Θ) (k : Block Δ.length) :
    {x // Feeds ops .unit w .unit k x} := by
  cases w.emptyLeftInv
  refine ⟨k, ?_⟩
  intro ρ allowed a z st dst h
  have e := w.splitEmptyLeft ρ
  change (w.split ρ).2 = ρ at e
  rw [e] at h
  exact @h

/-- Place the second component first. Its word stays on top of the
residual environment while the first component selects its operands. -/
private theorem pairFeeds {Ξ Ω : Ctx L.Base} (p : Producer L A Γ) (v : Cover Γ Ξ Θ)
    (q : Producer L B Ξ) (w : Cover Θ Δ Ω) (k : Block (Δ.length + 2)) :
    let u := v.flip.assoc w
    ∀ {m : Block (u.1.length+1)} {b : Block Ω.length},
    Feeds ops p (.right (x := B) u.2.2) .word k m →
    Feeds ops q u.2.1 .word m b → Feeds ops (.pair p v q) w (.pair .word .word) k b := by
  intro u m b first second ρ allowed a z st dst h
  refine @second ρ allowed a z st dst ?_
  refine @first (q.evalVal V ops (u.2.1.split ρ).1, (u.2.1.split ρ).2) allowed a z st dst ?_
  have eq := v.flip.splitAssoc w ρ
  dsimp only at eq
  rw [v.splitFlip] at eq
  let atPair := fun r : Env V Ξ × Env V Γ × Env V Δ =>
    k.Valid allowed (pack A (p.evalVal V ops r.2.1) :: pack B (q.evalVal V ops r.1) :: stack r.2.2)
      a z st dst
  change atPair ((v.split (w.split ρ).1).2, (v.split (w.split ρ).1).1, (w.split ρ).2) at h
  rw [eq] at h
  exact @h

/-- Every descent and resumption returns control to the tail loop.
The continuation carries the proof for precisely the block it receives. -/
private abbrev Search (α : Type) := Bounce (Option α)

set_option backward.match.sparseCases false in
private def producer {α : Type} (compiler : PureCompiler (L := L) ops) :
    {A : Ty L.Base} → {Γ Δ Θ : Ctx L.Base} → (p : Producer L A Γ) → (w : Cover Γ Δ Θ) →
    (args : Flat A) → (k : Block (Δ.length + args.width)) →
    ({x // Feeds ops p w args k x} → Search α) → Search α
  | _, _, _, _, .var, w, .word, k, done =>
    match variableCut ops w k with
    | some x => .more fun _ => done x
    | none => .done none
  | _, _, _, _, .var, _, .unit, _, _ => .done none
  | _, _, _, _, .var, _, .pair _ _, _, _ => .done none
  | _, _, _, _, .unit, w, .word, k, done => .more fun _ => done (unitCut ops w k)
  | _, _, _, _, .unit, w, .unit, k, done => .more fun _ => done (emptyCut ops w k)
  | A, _, Δ, _, .prim op p, w, .word, k, done =>
    if singleSlot A then
      match compiler op Δ.length with
      | none => .done none
      | some u => .more fun _ =>
        producer compiler p w u.args (k.before u.code u.gas) fun b => .more fun _ =>
          done ⟨b.val, fun ρ allowed a z st dst h => b.property ρ allowed a z st dst
            (Block.Valid.before h (fun cd => u.sound cd _ _ (height (w.split ρ).2)))⟩
    else .done none
  | _, _, _, _, .prim _ _, _, .unit, _, _ => .done none
  | _, _, _, _, .prim _ _, _, .pair _ _, _, _ => .done none
  | .sum A B, _, _, _, .inl p, w, .word, k, done =>
    if singleSlot (.sum A B) then .more fun _ =>
      producer compiler p w .word (k.before (.before .pop .push0) 4) fun b => .more fun _ =>
        done ⟨b.val, fun ρ allowed a z st dst h => b.property ρ allowed a z st dst (Block.Valid.before h
          (fun _ => Runs.then (Runs.pop (height (w.split ρ).2))
            (Runs.push0 (height (w.split ρ).2))))⟩
    else .done none
  | .sum A B, _, _, _, .inr p, w, .word, k, done =>
    if singleSlot (.sum A B) then .more fun _ =>
      producer compiler p w .word (k.before (.before .pop (.push ⟨0, by decide⟩ 1)) 5) fun b => .more fun _ =>
        done ⟨b.val, fun ρ allowed a z st dst h => b.property ρ allowed a z st dst (Block.Valid.before h
          (fun _ => Runs.then (Runs.pop (height (w.split ρ).2))
            (Runs.push ⟨0, by decide⟩ 1 (height (w.split ρ).2))))⟩
    else .done none
  | _, _, _, _, .pair _ _ _, _, .word, _, _ => .done none
  | .tensor A B, _, _, _, .pair p v q, w, .pair .word .word, k, done =>
    if singleSlot A && singleSlot B then
      let u := v.flip.assoc w
      .more fun _ => producer compiler p (.right (x := B) u.2.2) .word k fun x =>
        .more fun _ => producer compiler q u.2.1 .word x.val fun y =>
          .more fun _ => done ⟨y.val, pairFeeds p v q w k x.property y.property⟩
    else .done none
  | _, _, _, _, .pair _ _ _, _, .pair _ _, _, _ => .done none

/-! ## Transfers and handlers -/

private def outer (rt : Runtime L R E) (w : Fin 32) {A : Ty L.Base} :
    {D : Ctx L.Base} → (i : Elem A D) →
    Option {x : Handler rt A D (fun a => Relational.ret (ExitVal.inject i a)) // x.block.falls = none}
  | [_], .here => by
    have one : ∀ {A : Ty L.Base}, layoutOf A = .word →
        Option {x : Handler rt A [A] (fun a => Relational.ret (Sum.inl a)) // x.block.falls = none} := by
      intro A eq
      unfold Handler arity slots
      rw [eq]
      refine some ⟨⟨⟨[], none, returnWord, some 13⟩, ?_⟩, rfl⟩
      intro x; apply Implements.pure; intro a st allowed code pc stop p hits adj cd
      exact runReturn p cd (World.entry st) _
    cases A with
    | tensor => exact none
    | _ => exact one rfl
  | _ :: _ :: _, .here =>
    some ⟨⟨⟨[some (arity A)], none, .jump w, some 11⟩, by
      intro x; apply Implements.pure; intro a st allowed code pc stop p h adj cd
      exact ⟨11, Nat.le_refl _, p.runJump (slots_length A x) h.1 cd (World.entry st)⟩⟩, rfl⟩
  | [_], .there i => i.ofNil
  | _ :: _ :: _, .there i =>
    (outer rt w i).map fun sub =>
      ⟨⟨⟨none :: sub.val.block.live, sub.val.block.falls, sub.val.block.body, sub.val.block.gas⟩,
        fun x => by
          intro sent out st run ref ok
          cases run.down.down
          obtain ⟨st', change, done⟩ := sub.val.sound x (sent := sent)
            (out := .inr (ExitVal.inject i x, sent)) ⟨⟨rfl⟩⟩ ref True.intro
          refine ⟨st', change, ?_⟩
          intro a code pc stop p h _
          exact done (fun n => a (n+1)) p h (fun e => False.elim (e sub.property))⟩, sub.property⟩

set_option backward.match.sparseCases false in
private def transfer (rt : Runtime L R E) (w : Fin 32) {A : Ty L.Base} :
    {D : Ctx L.Base} → (i : Elem A D) → Bool →
    Option (Handler rt A D (fun a => Relational.ret (ExitVal.inject i a)))
  | _ :: _ :: _, .here, true =>
    some ⟨⟨[none], some (arity A), .skip, some 0⟩, by
      intro x
      apply Implements.pure
      intro a st allowed code pc stop p _ adj cd
      have eq : (a 0).2 = pc := (adj (fun h => nomatch h)).trans (Placed.skip p).symm
      refine ⟨0, Nat.le_refl _, ?_⟩
      change Machine.ReachesIn _ _ allowed _ _ ⟨(a 0).2, slots A x, World.entry st⟩
      rw [eq]
      exact .refl _⟩
  | _, i, _ => (outer rt w i).map Subtype.val

private theorem Implements.bind {d : Tree rt (A :: B :: D)}
    {f : Val V A → Tree rt (B :: D)} {body y : Block n} {k : Block (arity A)}
    (x : Implements rt body s (D := A :: B :: D) d)
    (handler : ∀ v, Implements rt k (slots A v) (D := B :: D) (f v))
    (glue : Links body k y) :
    Implements rt y s (D := B :: D) (Relational.bind d (Sum.elim f Relational.ret)) := by
  rintro sent out st ⟨mid, path, rest⟩ ref ok
  cases mid with
  | inl e =>
    cases rest.down.down
    obtain ⟨dst, ch, first⟩ := x path ref ok
    refine ⟨dst, ch, ?_⟩
    intro a code pc stop p hits adj cd
    obtain ⟨b, _, l, hl, eq, le, _⟩ := glue p hits adj
    exact Finishes.weaken (first (pushTarget b a) l hl (fun _ => eq) cd) le
  | inr v =>
    obtain ⟨item, mid⟩ := v
    obtain ⟨m, ch, first⟩ := x path ref True.intro
    cases item with
    | inr z =>
      cases rest.down.down
      refine ⟨m, ch, ?_⟩
      intro a code pc stop p hits adj cd
      obtain ⟨b, _, l, hl, eq, le, _⟩ := glue p hits adj
      exact Finishes.weaken (first (pushTarget b a) l hl (fun _ => eq) cd) le
    | inl v =>
      obtain ⟨dst, finish, done⟩ := handler v (sent := mid) rest ch.1 ok
      refine ⟨dst, changes.trans ch.2 finish, ?_⟩
      intro a code pc stop p hits adj cd
      obtain ⟨b, midPC, l, hl, eq, _, resume⟩ := glue p hits adj
      obtain ⟨g, le, run⟩ := first (pushTarget b a) l hl (fun _ => eq) cd
      change Machine.ReachesIn _ _ _ _ _ ⟨b.2, slots A v, World.entry m⟩ at run
      rw [eq] at run
      obtain ⟨_, done', lift⟩ := resume (cd := cd) (slots_length A v) le
        (Block.Valid.mono (done a) (rt.allowedMono ch.2))
      obtain ⟨a', le', last⟩ := done'
      refine ⟨g+a', lift le', ?_⟩
      generalize result (D := B :: D) a out = z at last ⊢
      cases z
      · exact run.ends last
      · exact run.trans last
      · exact run.ends last

private def handle {X : Type} {enc : X → List Nat} {d : X → Tree rt (A :: D)}
    {f : Val V A → Tree rt D}
    (x : Chunk rt n (A :: D) enc d) (k : Handler rt A D f) :
    Option (Chunk rt n D enc (fun ρ => Relational.bind (d ρ) (Sum.elim f Relational.ret))) := by
  cases D with
  | nil => exact none
  | cons B D =>
    exact (connect x.block k.block).map fun z =>
      ⟨z.val, fun ρ => Implements.bind (A := A) (B := B) (D := D) (f := f)
        (x.sound ρ) k.sound z.property⟩

private def joinCut {d : Env V Γ → Tree rt (A :: D)}
    {f : Env V (A :: Δ) → Tree rt D}
    (w : Cover Γ Δ Θ) (x : Lowered rt Γ (A :: D) d) (k : Taken rt A Δ D f) :
    Option (Lowered rt Θ D (fun ρ =>
      Relational.bind (d (w.split ρ).1) (Sum.elim (fun v => f (v, (w.split ρ).2)) Relational.ret))) := by
  cases Δ with
  | cons => exact none
  | nil =>
    cases w.emptyRightInv
    exact (handle x (closedHandler k)).map fun z => ⟨z.block, fun ρ => by
      have h := w.splitEmptyRight ρ
      change (w.split ρ).1 = ρ at h
      rw [h]
      exact @z.sound ρ⟩

/-! ## A back-edge carries the entire flat loop state -/

private def Feedback {l t : List (Option Nat)}
    (body : Fragment n none ⟨[], ports l⟩) (head : Fragment n none ⟨[], ports t⟩) : Prop :=
  ∀ {code pc stop} {a : Targets}, Placed head code pc stop (project t a) → Hits code t a →
    ∃ addr mid, Placed body code mid stop (project l (pushTarget (addr,pc) a)) ∧
      Hits code l (pushTarget (addr,pc) a) ∧
      ∀ {s : List Nat}, s.length = n → ∀ cd st allowed,
        ∃ g, Machine.ReachesIn cd code allowed ⟨pc,s,World.entry st⟩ g ⟨mid,s,World.entry st⟩

/-- Bind the head import when used. If all paths exit or abort, the
body needs neither a destination marker nor a jump target. -/
private def feedback {l : List (Option Nat)} (body : Fragment n none ⟨[], ports l⟩) :
    Option ((t : List (Option Nat)) ×
      {head : Fragment n none ⟨[], ports t⟩ // Feedback (l := l) (t := t) body head}) := by
  cases l with
  | nil =>
    exact some ⟨[], body, fun {_ pc _ _} p h =>
      ⟨0, pc, p, h, fun _ _ _ _ => ⟨0, .refl _⟩⟩⟩
  | cons i t =>
    cases i with
    | none =>
      exact some ⟨t, body, fun {_ pc _ _} p h =>
        ⟨0, pc, p, h, fun _ _ _ _ => ⟨0, .refl _⟩⟩⟩
    | some k =>
      by_cases eq : k = n
      · subst k
        refine some ⟨t, .seq .jumpdest .backward body, ?_⟩
        intro code pc stop a p hits
        obtain ⟨addr, hit, mark, here⟩ := Placed.backLink p
        exact ⟨addr, pc+1, here, ⟨hit,hits⟩, fun hs cd st _ =>
          ⟨1, runDest mark (hs.symm ▸ here.entry) cd (World.entry st)⟩⟩
      · exact none

/-- Induct on the supplied finite run. Each re-entry crosses the head,
threads the new store and restricts all later access to the original grant. -/
private theorem Implements.iter {l t : List (Option Nat)} {gas : Option Nat}
    {body : Fragment (arity A) none ⟨[], ports l⟩}
    {head : Fragment (arity A) none ⟨[], ports t⟩}
    (link : Feedback (l := l) (t := t) body head)
    {f : Val V A → Tree rt (A :: B :: D)}
    (step : ∀ x, Implements rt ⟨l, none, body, gas⟩ (slots A x)
      (D := A :: B :: D) (f x)) (x : Val V A) :
    Implements rt ⟨t,none,head,none⟩ (slots A x) (D := B :: D) (Relational.iter f x) := by
  intro sent out st run ref ok
  let headBlock : Block (arity A) := ⟨t, none, head, none⟩
  let inv := fun (a : Val V A × R) (z : Relational.Out R E (ExitVal V (B :: D))) =>
    PLift (∀ st, rt.Refines a.2 st → good rt z →
      ∃ dst, changes rt a.2 st dst z ∧ ∀ t,
        headBlock.Valid (rt.Allowed a.2) (slots A a.1) t
          (result (D := B :: D) t z) st dst)
  refine (Loop.elim (R := inv) ?_ ?_ run).down st ref ok
  · rintro ⟨v,s⟩ z path
    refine ⟨?_⟩
    intro src valid clean
    have goodStep : good rt (Relational.pack (A := Val V A) (.inl z)) := by
      cases z <;> exact clean
    obtain ⟨dst, ch, done⟩ := step v (sent := s) path valid goodStep
    refine ⟨dst, by cases z <;> exact ch, ?_⟩
    intro t code pc stop p hits _ cd
    obtain ⟨addr, _, here, targets, enter⟩ := link p hits
    obtain ⟨_, enter⟩ := enter (slots_length A v) cd src (rt.Allowed s)
    have last := done (pushTarget (addr,pc) t) here targets
      (fun h => False.elim (h rfl)) cd
    have endRun := (Finishes.prepend enter last).weaken (a := none) (fun _ => True.intro)
    cases z <;> exact endRun
  · rintro ⟨v,s⟩ ⟨w,mid⟩ z path ih
    refine ⟨?_⟩
    intro src valid clean
    obtain ⟨store, ch, first⟩ := step v (sent := s) path valid True.intro
    obtain ⟨dst, last, done⟩ := ih.down store ch.1 clean
    refine ⟨dst, changes.trans ch.2 last, ?_⟩
    intro t code pc stop p hits adj cd
    obtain ⟨addr, _, here, targets, enter⟩ := link p hits
    obtain ⟨_, enter⟩ := enter (slots_length A v) cd src (rt.Allowed s)
    obtain ⟨g, _, back⟩ := first (pushTarget (addr,pc) t) here targets
      (fun h => False.elim (h rfl)) cd
    change Machine.ReachesIn _ _ _ _ _ ⟨pc, slots A w, World.entry store⟩ at back
    have rest := (done t p hits adj cd).mono (rt.allowedMono ch.2)
    exact (Finishes.prepend (enter.trans back) rest).weaken (fun _ => True.intro)

private def iterate {f : Val V A → Tree rt (A :: D)} (k : Handler rt A (A :: D) f) :
    Option (Handler rt A D (Relational.iter f)) := by
  cases D with
  | nil => exact none
  | cons B D =>
    rcases k with ⟨⟨live,fall,body,gas⟩,step⟩
    cases fall with
    | some => exact none
    | none =>
      refine (feedback (l := live) body).map ?_
      rintro ⟨t, head, link⟩
      exact ⟨⟨t,none,head,none⟩, Implements.iter (A := A) (B := B) (D := D)
        (f := f) (gas := gas) link step⟩

/-- Defer materializing a discarded argument until the enclosing rule
knows whether it even occupies a stack slot. JUMPI consumes the tag, so
the two unit arms need no PUSH/POP when the payload is unused. -/
private inductive Demand (rt : Runtime L R E) (A : Ty L.Base) (Γ D : Ctx L.Base)
    (f : Env V (A :: Γ) → Tree rt D) where
  | use (c : Taken rt A Γ D f)
  | discard (block : Block Γ.length)
      (sound : ∀ v ρ, Implements rt block (stack ρ) (D := D) (f (v, ρ)))

private def Demand.receive {f : Env V (A :: Γ) → Tree rt D} :
    Demand rt A Γ D f → Taken rt A Γ D f
  | .use c => c
  | .discard b h => by
    cases A with
    | tensor A B =>
      exact ⟨b.before (.before .pop .pop) 4, fun ρ =>
        Implements.prepend (h ρ.1 ρ.2) (fun _ => Runs.then
          (Runs.pop (s := pack B ρ.1.2 :: stack ρ.2) (congrArg Nat.succ (height ρ.2))) (Runs.pop (height ρ.2)))⟩
    | _ => exact ⟨b.before .pop 2, fun ρ =>
        Implements.prepend (h ρ.1 ρ.2) (fun _ => Runs.pop (height ρ.2))⟩

private def Demand.unitArm
    {f : Env V (.one :: Γ) → Tree rt D} :
    Demand rt .one Γ D f → Lowered rt Γ D (fun ρ => f (⟨⟩, ρ))
  | .use c => Chunk.prepend (Γ := Γ) (Δ := .one :: Γ) c .push0 2 (fun ρ => (⟨⟩, ρ)) (fun ρ _ => Runs.push0 (height ρ))
  | .discard b h => ⟨b, h ⟨⟩⟩

/-- After JUMPI consumes the tag, each arm removes exactly the slots used
only by its sibling. Shared slots keep their relative order on both paths. -/
private def Chunk.restrict {f : Env V Γ → Tree rt D}
    (c : Lowered rt Γ D f) (t : Thin Γ Θ) :
    Option (Lowered rt Θ D (fun ρ => f (t.select ρ))) := do
  let q ← trim 0 t
  return c.prepend q.project q.gas t.select (fun ρ cd => by
    intro _ _ _ st placed
    have run := q.run cd (All.map pack ρ) st placed
    rw [mapThin] at run
    exact run)

private def choice
    {f : Env V (A :: Γ) → Tree rt D} {g : Env V (B :: Δ) → Tree rt D}
    (w : Fin 32) (l : Demand rt A Γ D f) (c : Cover Γ Δ Θ) (r : Demand rt B Δ D g) :
    Option (Demand rt (.sum A B) Θ D (fun ρ =>
      Sum.elim (fun v => f (v, (c.split ρ.2).1)) (fun v => g (v, (c.split ρ.2).2)) ρ.1)) := by
  cases A with
  | one =>
    cases B with
    | one =>
      refine (l.unitArm.restrict c.thinLeft).bind fun a =>
        (r.unitArm.restrict c.thinRight).bind fun b => ?_
      cases h : a.block.falls with
      | some => exact none
      | none =>
        refine (unite a.block.live b.block.live).map fun u => ?_
        refine .use ⟨Block.branch w a.block b.block h u, ?_⟩
        rintro ⟨v | v, ρ⟩ sent z st run ref ok
        · change (f (v, (c.split ρ).1)) sent z at run
          rw [← c.selectLeft ρ] at run
          obtain ⟨st', ch, done⟩ := a.sound ρ run ref ok
          exact ⟨st', ch, fun t => Block.Valid.left (done t) (height ρ) w h u⟩
        · change (g (v, (c.split ρ).2)) sent z at run
          rw [← c.selectRight ρ] at run
          obtain ⟨st', ch, done⟩ := b.sound ρ run ref ok
          exact ⟨st', ch, fun t => Block.Valid.right (done t) (height ρ) w h u⟩
    | _ => exact none
  | _ => exact none

/-- Match the response layout with the stack expected by its consumer. -/
private def Demand.after {f : Env V (A :: Γ) → Tree rt D}
    (k : Demand rt A Γ D f) (r : Flat A) :
    Option {b : Block (Γ.length + r.width) // ∀ x ρ,
      Implements rt b (r.push x (stack ρ)) (D := D) (f (x, ρ))} := by
  cases r with
  | word =>
    cases A with
    | tensor | zero => exact none
    | sum X Y =>
      exact if singleSlot (.sum X Y) then
        some ⟨k.receive.block, fun x ρ => k.receive.sound (x, ρ)⟩ else none
    | _ => exact some ⟨k.receive.block, fun x ρ => k.receive.sound (x, ρ)⟩
  | unit => exact some ⟨k.unitArm.block, fun _ ρ => k.unitArm.sound ρ⟩
  | @pair X Y l r =>
    cases l with
    | word =>
      cases r with
      | word =>
        exact if singleSlot X && singleSlot Y then
          some ⟨k.receive.block, fun x ρ => k.receive.sound (x, ρ)⟩ else none
      | _ => exact none
    | _ => exact none

private theorem Implements.request {op : L.Eff A B} {args : Flat A} {reply : Flat B}
    {code : Closed (n + args.width) (n + reply.width)}
    (sound : Returns rt op n args reply code g)
    (never : ∀ x sent e, rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e → False)
    {k : Block (n + reply.width)} {f : Val V B → Tree rt D} (x : Val V A)
    (len : s.length = n)
    (h : ∀ y, Implements rt k (reply.push y s) (D := D) (f y)) :
    Implements rt (k.before code g) (args.push x s) (D := D)
      (fun sent => Relational.resume f (rt.machine (⟨op,x⟩,sent))) := by
  intro sent out st run ref ok
  cases step : rt.machine (⟨op, x⟩, sent) with
  | inl err =>
    rw [step] at run
    cases run.down.down
    exact (never x sent err step ok).elim
  | inr pair =>
    obtain ⟨y, mid⟩ := pair
    rw [step] at run
    obtain ⟨midSt, midRef, first, path⟩ := sound x step ref
    obtain ⟨dst, last, done⟩ := h y (sent := mid) run midRef ok
    exact ⟨dst, changes.trans first last, fun a =>
      Block.Valid.step (Block.Valid.mono (done a) (rt.allowedMono first)) fun cd => path cd s len⟩

private theorem Implements.abort {op : L.Eff A .zero}
    {f : Val (V (B := L.Base)) .zero → Tree rt D} (x : Val V A)
    (len : s.length = n) :
    Implements rt ⟨[], none, revertCode (h := n), some 4⟩ s (D := D)
      (fun sent => Relational.resume f (rt.machine (⟨op,x⟩,sent))) := by
  intro sent out st run _ _
  cases step : rt.machine (⟨op, x⟩, sent) with
  | inl e =>
    rw [step] at run
    cases run.down.down
    refine ⟨st, True.intro, ?_⟩
    intro a code pc stop p _ _ cd
    exact ⟨4, Nat.le_refl _, runRevert p len cd (World.entry st)⟩
  | inr y => exact PEmpty.elim y.1

private def feed {p : Producer L A Γ} {w : Cover Γ Δ Θ} {args : Flat A}
    {k : Block (Δ.length + args.width)}
    (x : {x // Feeds ops p w args k x})
    (f : Env V Θ → Tree rt D)
    (ok : ∀ ρ, Implements rt k
      (args.push (p.evalVal V ops (w.split ρ).1) (stack (w.split ρ).2)) (D := D) (f ρ)) :
    Lowered rt Θ D f :=
  ⟨x.val, fun ρ => by
    intro sent z st run ref goodRun
    obtain ⟨dst, change, done⟩ := ok ρ run ref goodRun
    exact ⟨dst, change, fun a => x.property ρ (rt.Allowed sent) a _ st dst (done a)⟩⟩

private def resume {α β : Type} (k : β → Search α) : Option β → Search α
  | none => .done none
  | some x => .more fun _ => k x

private def asWord {f : Env V (A :: Γ) → Tree rt D}
    (x : Lowered rt (A :: Γ) D f) : Option (Demand rt A Γ D f) := by
  cases A with
  | tensor | zero => exact none
  | sum X Y => exact if singleSlot (.sum X Y) then some (.use x) else none
  | _ => exact some (.use x)

private def initLoop {α : Type} (compiler : PureCompiler (L := L) ops)
    (p : Producer L A Γ) {f : Val V A → Tree rt D} (k : Handler rt A D f)
    (done : Lowered rt Γ D (fun ρ => f (p.evalVal V ops ρ)) → Search α) : Search α :=
  let w := (Cover.allRight Γ).flip
  .more fun _ => producer compiler p w (layoutOf A)
    (k.resize (Nat.zero_add _).symm).block fun x => .more fun _ =>
      done (feed x _ fun ρ => by
        have e := w.splitEmptyRight ρ
        change (w.split ρ).1 = ρ at e
        rw [e]
        exact @(k.resize (Nat.zero_add _).symm).sound _)

private def request {α : Type} (compiler : PureCompiler (L := L) ops)
    {op : L.Eff A B} (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    {f : Env V (B :: Δ) → Tree rt D} (u : EffectCode rt op Δ.length)
    (next : (Demand rt B Δ D f → Search α) → Search α)
    (done : Lowered rt Θ D (fun ρ sent =>
      Relational.resume (fun y => f (y,(w.split ρ).2))
        (rt.machine (⟨op, p.evalVal V ops (w.split ρ).1⟩, sent))) → Search α) : Search α :=
  match u.reply with
  | .returning reply code gas sound never =>
    let args := u.args
    .more fun _ => next fun target =>
      match target.after reply with
      | none => .done none
      | some c => .more fun _ =>
        producer compiler p w args (c.val.before code gas) fun x => .more fun _ =>
          done (feed x _ fun ρ =>
            Implements.request (op := op) (args := args) (reply := reply)
              (f := fun y => f (y,(w.split ρ).2)) sound never _ (height (w.split ρ).2)
              (fun y => c.property y (w.split ρ).2))
  | .zero =>
    .more fun _ => producer compiler p w u.args ⟨[], none, revertCode, some 4⟩ fun x =>
      .more fun _ => done (feed x _ fun ρ =>
        Implements.abort (op := op) (f := fun y => f (y,(w.split ρ).2))
          (p.evalVal V ops (w.split ρ).1)
          ((u.args.pushLength _ _).trans (congrArg (· + u.args.width) (height (w.split ρ).2))))

set_option backward.match.sparseCases false in
mutual
  private def consumer {α : Type} (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (width : Fin 32) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      Bool → (Demand rt A Γ D (fun ρ => k.eval (ElgotModel.rel rt.machine ops) ρ.2 ρ.1) → Search α) → Search α
    | _, _, _, .covar i, adj, done =>
      resume (fun x => done (.use (takeHandler x))) (transfer rt width i adj)
    | _, _, _, .absurd, _, done => .more fun _ =>
      done (.discard ⟨[],none,revertCode,some 4⟩ (fun x => PEmpty.elim x))
    | .tensor A B, _, _, .split d, adj, done =>
      if singleSlot A && singleSlot B then .more fun _ =>
        command compiler effects width d adj fun x => .more fun _ =>
          done (.use ⟨x.block, fun ρ => x.sound (ρ.1.1,ρ.1.2,ρ.2)⟩)
      else .done none
    -- Forwarding a flat argument needs no aggregate variable in the stack ABI.
    | _, _, [], .muTilde (.cut .var (.left .nil) k), adj, done => .more fun _ =>
      consumer compiler effects width k adj done
    | _, _, [], .muTilde (.join (.cut .var (.left .nil) k) (.left .nil) h), adj, done =>
      .more fun _ => consumer compiler effects width k true fun x => .more fun _ =>
        consumer compiler effects width h adj fun y =>
          resume (fun z => done (.use (takeHandler z)))
            (handle (closedHandler x.receive) (closedHandler y.receive))
    | _, _, _, .muTilde d, adj, done => .more fun _ =>
      command compiler effects width d adj fun x => resume done (asWord x)
    | _, _, _, .drop d, adj, done => .more fun _ =>
      command compiler effects width d adj fun x => .more fun _ =>
        done (.discard x.block (fun _ ρ => x.sound ρ))
    | _, _, _, .caseSum l c r, adj, done => .more fun _ =>
      consumer compiler effects width l false fun a => .more fun _ =>
        consumer compiler effects width r adj fun b => resume done (choice width a c b)

  private def command {α : Type} (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (width : Fin 32) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) →
      Bool → (Lowered rt Γ D (d.eval (ElgotModel.rel rt.machine ops)) → Search α) → Search α
    | _, _, .cut (A := A) p w k, adj, done => .more fun _ =>
      consumer compiler effects width k adj fun target =>
        let c := target.receive
        .more fun _ => producer compiler p w (layoutOf A) c.block fun x => .more fun _ =>
          done (feed x _ (fun ρ => c.sound (p.evalVal V ops (w.split ρ).1, (w.split ρ).2)))
    | _, _, .join d w k, adj, done => .more fun _ =>
      command compiler effects width d true fun x => .more fun _ =>
        consumer compiler effects width k adj fun y => resume done (joinCut w x y.receive)
    | _, _, .loop p k, _, done => .more fun _ =>
      consumer compiler effects width k false fun x =>
        resume (fun c => initLoop compiler p c done) (iterate (closedHandler x.receive))
    | _, _, .perform op p w k, adj, done =>
      match effects op _ with
      | none => .done none
      | some u => request compiler p w (f := fun ρ => k.eval (ElgotModel.rel rt.machine ops) ρ.2 ρ.1)
          u (consumer compiler effects width k adj) done
end

/-! ## Closed programs -/

/-- An ABI supplies one word per input occurrence, in context order. -/
structure Input {S : Type u} (Γ : Ctx S) where
  read : CallData → Env V Γ
  code : Closed 0 Γ.length
  gas : Nat
  sound : ∀ cd, Runs code cd [] (stack (read cd)) gas

/-- A successful lowering leaves address and static peak checks to assembly. -/
structure Program (answer : CallData → Nat) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Nat
  confined : ∀ {code}, assemble fragment = some code → ∀ cd st,
    ∃ g, g ≤ gas ∧ Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st [])

/-- Forget the empty access bound when only the returned word and store matter. -/
theorem Program.sound {answer : CallData → Nat} (p : Program answer)
    (ok : assemble p.fragment = some code) (cd : CallData) (st : Storage) :
    ∃ g, g ≤ p.gas ∧ Machine.Ends cd code ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st []) := by
  obtain ⟨g, le, run⟩ := p.confined ok cd st
  exact ⟨g, le, run.toEnds⟩

/-- Compiled behavior for every finite source run, with a cap when known.
A fault outside the source contract gives no execution guarantee. -/
structure StateProgram (rt : Runtime L R E)
    (f : CallData → Relational.Comp R E (Nat ⊕ PEmpty.{1})) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Option Nat
  sound : ∀ {code}, assemble fragment = some code → ∀ cd {sent z sent' st},
    f cd sent (.inr (z, sent')) → rt.Refines sent st →
    ∃ g st', Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (Sum.elim id PEmpty.elim z)) st' []) ∧
      rt.Refines sent' st' ∧ rt.Change sent sent' st st'
  abort : ∀ {code}, assemble fragment = some code → ∀ cd {sent e st},
    f cd sent (.inl e) → rt.Reverts e → rt.Refines sent st →
    ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], World.entry st⟩ g (.reverted [])

theorem StateProgram.framed [PRSA R] {Bad : E → Type b}
    {f : CallData → Relational.Comp R E (Nat ⊕ PEmpty.{1})}
    (p : StateProgram rt f) (law : Framing rt Bad) (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (st : Storage) (ref : rt.Refines whole st) (loc : Relational.Local Bad (f cd)) {z}
    (run : f cd sent (.inr (z, sent'))) :
    ∃ g st' whole', Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (Sum.elim id PEmpty.elim z)) st' []) ∧ rt.Refines sent' st' ∧
      rt.Refines whole' st' ∧ (∀ j, law.Untouched sent j → st' j = st j) ∧
      Nonempty (f cd whole (.inr (z, whole'))) ∧ Nonempty (PRSA.Sep sent' frame whole') := by
  obtain ⟨g, dst, le, ends, ref', ch⟩ := p.sound asm cd run (law.restrict σ ref)
  obtain ⟨w, sep, path⟩ := loc σ run
  exact ⟨g, dst, w, le, ends, ref', law.rejoin σ sep ref ref' ch,
    law.preserves ch, ⟨path⟩, ⟨sep⟩⟩

theorem StateProgram.framedAbort [PRSA R] {Bad : E → Type b}
    {f : CallData → Relational.Comp R E (Nat ⊕ PEmpty.{1})}
    (p : StateProgram rt f) (law : Framing rt Bad) (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole : R} (σ : PRSA.Sep sent frame whole)
    (st : Storage) (ref : rt.Refines whole st) (loc : Relational.Local Bad (f cd)) {e}
    (run : f cd sent (.inl e)) (clean : rt.Reverts e) :
    ∃ g, Within p.gas g ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], World.entry st⟩ g (.reverted []) ∧
      Nonempty (f cd whole (.inl e)) := by
  obtain ⟨g, le, ends⟩ := p.abort asm cd run clean (law.restrict σ ref)
  exact ⟨g, le, ends, ⟨loc σ run (law.revertsSafe e clean)⟩⟩

/-- The compilation certificate is indexed by the source interaction tree.
Only the fragment and gas bound are retained at runtime. -/
structure AcyclicProgram (rt : Runtime L R E)
    (f : CallData → Container.Free (Eff L V) (Nat ⊕ PEmpty.{1})) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Nat
  sound : ∀ {code}, assemble fragment = some code → ∀ cd {sent z sent' st},
    rt.machine.run (f cd) sent = .inr (z, sent') → rt.Refines sent st →
    ∃ g st', g ≤ gas ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (Sum.elim id PEmpty.elim z)) st' []) ∧
      rt.Refines sent' st' ∧ rt.Change sent sent' st st'

/-- Lift local simulation over the original caller frame. The final whole
is obtained from the machine's locality witness for this same run. -/
theorem AcyclicProgram.framed [PRSA R] {Bad : E → Type b}
    {f : CallData → Container.Free (Eff L V) (Nat ⊕ PEmpty.{1})}
    (p : AcyclicProgram rt f) (law : Framing rt Bad) (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (st : Storage) (ref : rt.Refines whole st) {z}
    (run : rt.machine.run (f cd) sent = .inr (z, sent')) :
    ∃ g st' whole', g ≤ p.gas ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (Sum.elim id PEmpty.elim z)) st' []) ∧ rt.Refines sent' st' ∧
      rt.Refines whole' st' ∧ (∀ j, law.Untouched sent j → st' j = st j) ∧
      rt.machine.run (f cd) whole = .inr (z, whole') ∧ Nonempty (PRSA.Sep sent' frame whole') := by
  obtain ⟨g, dst, le, ends, ref', ch⟩ := p.sound asm cd run (law.restrict σ ref)
  have localRun := Container.Machine.Local.run law.locality (f cd) σ
  rw [run] at localRun
  let out : Container.LocalStep frame (z, sent') (rt.machine.run (f cd) whole) := localRun.down
  exact ⟨g, dst, out.whole, le, ends, ref', law.rejoin σ out.sep ref ref' ch,
    law.preserves ch, out.eq, ⟨out.sep⟩⟩

private def close {a : L.Base} (input : Input Γ) (b : Block Γ.length) (f : CallData → Tree rt [.base a])
    (sound : ∀ cd, Implements rt b (stack (input.read cd)) (D := [.base a]) (f cd)) :
    Option (StateProgram rt f) := by
  rcases b with ⟨mask, fall, body, gas⟩
  cases mask with
  | cons => exact none
  | nil =>
    cases fall with
    | some => exact none
    | none =>
      refine some ⟨input.code.before body, plus (some input.gas) gas, ?_, ?_⟩
      · intro code asm cd sent z sent' st run ref
        obtain ⟨dst, changed, done⟩ := sound cd run ref True.intro
        obtain ⟨_, start, p⟩ := Placed.before (assemble_placed asm)
        obtain ⟨g, le, path⟩ := Finishes.prepend
          ((input.sound cd (World.entry st) start).mono (fun _ h => h.elim))
          (done (fun _ => (0,0)) p True.intro (fun h => False.elim (h rfl)) cd)
        exact ⟨g, dst, le, path, changed⟩
      · intro code asm cd sent e st run clean ref
        obtain ⟨_, _, done⟩ := sound cd run ref clean
        obtain ⟨_, start, p⟩ := Placed.before (assemble_placed asm)
        exact Finishes.prepend
          ((input.sound cd (World.entry st) start).mono (fun _ h => h.elim))
          (done (fun _ => (0,0)) p True.intro (fun h => False.elim (h rfl)) cd)

/-- Compile one word-returning command. Successful assembly simulates every
finite run ending in a return or a clean abort. Unresolved exits and
fall-through at the outer boundary fail closed. -/
def compileRel (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (width : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L [.base a] Γ) :
    Option (StateProgram rt (fun cd => d.eval (ElgotModel.rel rt.machine ops) (input.read cd))) := do
  guard (Γ.all singleSlot)
  let x ← (command compiler effects width d false (fun x => .done (some x))).run
  close (a := a) input x.block _ (fun cd => x.sound (input.read cd))

/-- Recover a static gas bound and the free interaction contract on an
acyclic command, using the same compiled fragment. -/
def compileState (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (width : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L [.base a] Γ) (ha : d.isAcyclic) :
    Option (AcyclicProgram rt (fun cd => d.evalFree V ops ha (input.read cd))) := do
  let p ← compileRel compiler effects width input d
  match eq : p.gas with
  | none => none
  | some bound =>
    some ⟨p.fragment, bound, by
      intro code asm cd sent z sent' st run ref
      obtain ⟨path⟩ := (d.evalFree_rel rt.machine ops ha (input.read cd) sent _).mpr run
      obtain ⟨g, dst, le, ok⟩ := p.sound asm cd path ref
      rw [eq] at le
      exact ⟨g, dst, le, ok⟩⟩

private def silent (L : Sig) : Runtime L Unit Unit where
  machine := fun _ => .inl ()
  Refines := fun _ _ => True
  Change := fun _ _ s t => t = s
  Reverts := fun _ => False
  Allowed := fun _ _ => False
  allowedMono _ _ h := h
  refl := rfl
  trans h k := k.trans h

private def unaryOnly (compiler : Compiler (L := L) ops) : PureCompiler (L := L) ops :=
  fun op h => (compiler op h).map fun u => ⟨.word, u.code, u.gas, u.sound⟩

/-- Lower a pure acyclic command returning one word for the supplied ABI.
Unsupported terms and unresolved exits have no compiled program. -/
def compilePureWith (compiler : PureCompiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L [.base a] Γ) (hd : d.isStraight) :
    Option (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) := do
  let p ← compileState (rt := silent L) compiler (fun _ _ => none) width input d (d.acyclicOfStraight hd)
  return ⟨p.fragment, p.gas, by
    intro code asm cd st
    have run := Container.Machine.runCongr (d.evalRunPure (LawfulModel.free L V ops) hd (input.read cd))
      (Homotopy.refl (silent L).machine) ()
    obtain ⟨g, dst, le, ends, _, same⟩ := p.sound asm cd (st := st) run True.intro
    change dst = st at same
    cases same
    exact ⟨g, le, ends⟩⟩

/-- Specialize pure lowering to one-word primitive operands. -/
def compileWith (compiler : Compiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L [.base a] Γ) (hd : d.isStraight) :
    Option (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) :=
  compilePureWith (unaryOnly compiler) width input d hd

/-- End-to-end elimination rule for partial lowering and assembly. The
bound comes from the very program whose emission succeeded. -/
theorem compileWith_sound (compiler : Compiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L [.base a] Γ) (hd : d.isStraight)
    (ok : (compileWith compiler width input d hd).bind (fun p => assemble p.fragment) = some code)
    (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ ((compileWith compiler width input d hd).map Program.gas).getD 0 ∧
      Machine.Ends cd code ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (ExitVal.get (d.runPure V ops hd (input.read cd)))) st []) := by
  cases h : compileWith compiler width input d hd with
  | none => rw [h] at ok; cases ok
  | some p =>
    rw [h] at ok
    exact p.sound ok cd st

/-- Calldata word zero and a Boolean at byte 32. Zero selects the left arm. -/
def inputs {S : Type u} {a : S} (cd : CallData) : Env V [.base a, .sum .one .one] :=
  (wrap256 (cd.word 0), (if wrap256 (cd.word 32) = 0 then .inl ⟨⟩ else .inr ⟨⟩), ⟨⟩)

def wordFlag {S : Type u} {a : S} : Input [.base a, .sum .one .one] where
  read := inputs
  code := .before (.push ⟨0, by decide⟩ 32) (.before .calldataload
    (.before .iszero (.before .iszero (.before .push0 .calldataload))))
  gas := 17
  sound cd := by
    intro code pc stop st p
    have run := Runs.then (Runs.push (cd := cd) ⟨0, by decide⟩ 32 (s := []) rfl)
      (Runs.then (Runs.calldataload rfl)
        (Runs.then (Runs.iszero rfl) (Runs.then (Runs.iszero rfl)
          (Runs.then (Runs.push0 (s := [_]) rfl) (Runs.calldataload rfl))))) st p
    change Machine.ReachesIn cd code (fun _ => False) _ 17
      ⟨stop,[wrap256 (cd.word 0), if wrap256 (if wrap256 (wrap256 (cd.word 32)) = 0 then 1 else 0) = 0
        then 1 else 0],st⟩ at run
    rw [wrap256_idempotent] at run
    unfold inputs
    split <;> rename_i flag
    · rw [if_pos flag] at run
      exact run
    · rw [if_neg flag] at run
      exact run

/-- Compile using the two-argument calldata convention. -/
def compile (compiler : Compiler (L := L) ops) (width : Fin 32) {a b : L.Base}
    (d : Command L [.base b] [.base a, .sum .one .one]) (hd : d.isStraight) :=
  compileWith compiler width wordFlag d hd

end Sonatina.Typed.Lower
