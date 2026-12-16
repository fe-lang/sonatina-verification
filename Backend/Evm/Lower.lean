import Backend.Evm.Steps
import Sonatina.Sequent

/-!
# Compiling sequents to co-contextual bytecode

The input stack follows the order of occurrences in the source context.
A cut brings the selected argument to the top. A join binds the first
exit of its body to a single emitted handler. The remaining exits keep
their original destinations. Each recursive result contains typed code,
a gas bound and an erased proof about that code in any enclosing layout.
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

abbrev Storage := Nat → Nat

/-- The change relation composes through sequencing. For empty effects it
is literal equality, which lets the pure API preserve arbitrary functions
without appealing to function extensionality. Allowed bounds all accesses
during a successful request. Later permissions must be included in the
initial permissions, even when a request changes the resource. -/
structure Runtime (L : Sig) (R : Type r) (E : Type err) where
  machine : Container.Machine (Eff L V) R E
  Refines : R → Storage → Prop
  Change : R → R → Storage → Storage → Prop
  Allowed : R → Nat → Prop
  allowedMono : ∀ {s t a b}, Change s t a b → ∀ q, Allowed t q → Allowed s q
  refl : ∀ {s st}, Change s s st st
  trans : ∀ {s t u a b c}, Change s t a b → Change t u b c → Change s u a c

variable {R : Type r} {E : Type err} {rt : Runtime L R E}

/-- Conditions for extending a successful local run to a disjoint caller
frame. Unrepresented slots may also be protected by Untouched. -/
structure Framing (rt : Runtime L R E) [PRSA R] (Bad : E → Type b) where
  locality : rt.machine.Local Bad
  Untouched : R → Nat → Prop
  restrict : ∀ {s f t st}, PRSA.Sep s f t → rt.Refines t st → rt.Refines s st
  preserves : ∀ {s s' st st'}, rt.Change s s' st st' → ∀ j, Untouched s j → st' j = st j
  rejoin : ∀ {s s' f t t' st st'}, PRSA.Sep s f t → PRSA.Sep s' f t' →
    rt.Refines t st → rt.Refines s' st' → rt.Change s s' st st' → rt.Refines t' st'

/-- Operand placement at a primitive boundary. A nullary operation can
consume unit without materializing it. Tensor components occupy one slot each. -/
inductive Args {S : Type u} : Ty S → Type u where
  | word {A} : Args A
  | unit : Args .one
  | pair {A B} : Args (.tensor A B)

def Args.width {S : Type u} : {A : Ty S} → Args A → Nat
  | _, .word => 1
  | _, .unit => 0
  | _, .pair => 2

def Args.push {S : Type u} : {A : Ty S} → Args A → Val V A → List Nat → List Nat
  | A, .word, v, s => pack A v :: s
  | _, .unit, _, s => s
  | .tensor A B, .pair, v, s => pack A v.1 :: pack B v.2 :: s

/-- Unit-returning operations such as SSTORE leave no word on the stack. -/
inductive Reply {S : Type u} : Ty S → Type u where
  | word {A} : Reply A
  | unit : Reply .one

def Reply.width {S : Type u} : {A : Ty S} → Reply A → Nat
  | _, .word => 1
  | _, .unit => 0

def Reply.push {S : Type u} : {A : Ty S} → Reply A → Val V A → List Nat → List Nat
  | A, .word, v, s => pack A v :: s
  | _, .unit, _, s => s

structure PureCode (ops : PureOp L V) (op : L.Pure A B) (h : Nat) where
  args : Args A
  code : Closed (h + args.width) (h+1)
  gas : Nat
  sound : ∀ (cd : CallData) (x : Val V A) (s : List Nat), s.length = h →
    Runs code cd (args.push x s) (pack B (ops op x) :: s) gas

abbrev PureCompiler (ops : PureOp L V) :=
  {A B : Ty L.Base} → (op : L.Pure A B) → (h : Nat) → Option (PureCode ops op h)

/-- Simulation of one primitive on its sent state. The proof works with
any tail, calldata and placement of the instruction sequence. -/
structure EffectCode (rt : Runtime L R E) (op : L.Eff A B) (h : Nat) where
  args : Args A
  reply : Reply B
  code : Closed (h + args.width) (h + reply.width)
  gas : Nat
  sound : ∀ (x : Val V A) {sent y sent' st},
    rt.machine (⟨op, x⟩, sent) = .inr (y, sent') → rt.Refines sent st →
    ∃ st', rt.Refines sent' st' ∧ rt.Change sent sent' st st' ∧
      ∀ (cd : CallData) (s : List Nat), s.length = h →
        RunsWith code cd (rt.Allowed sent) (args.push x s) st (reply.push y s) st' gas

abbrev EffectCompiler (rt : Runtime L R E) :=
  {A B : Ty L.Base} → (op : L.Eff A B) → (h : Nat) → Option (EffectCode rt op h)

/-! ## Live exits

A live bit denotes one import at stack height one. A missing bit still
counts as an exit occurrence. Only two uses of the *same* occurrence
contract. The last, external return is inlined at every use. -/

/-- A live occurrence carries the emitted byte offset and its instruction
index. A fall-through edge needs only the index. -/
private abbrev Targets := Nat → Nat × Nat

private def ports : List Bool → List Nat
  | [] => []
  | true :: m => 1 :: ports m
  | false :: m => ports m

private def project : (m : List Bool) → Targets → Addresses (ports m)
  | [], _ => ⟨⟩
  | true :: m, t => ((t 0).1, project m (fun n => t (n+1)))
  | false :: m, t => project m (fun n => t (n+1))

private def Hits (code : List Opcode) : List Bool → Targets → Prop
  | [], _ => True
  | true :: m, t => jumpTarget code (t 0).1 = some (t 0).2 ∧ Hits code m (fun n => t (n+1))
  | false :: m, t => Hits code m (fun n => t (n+1))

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

private def both (w : Wires X Y Z) : Wires (1 :: X) (1 :: Y) (1 :: Z) :=
  ⟨1 :: w.xs, 1 :: w.ys, 1 :: w.zs, .both w.witness,
    congrArg (1 :: ·) w.hx, congrArg (1 :: ·) w.hy, congrArg (1 :: ·) w.hz⟩

private theorem get_both (w : Wires X Y Z) :
    w.both.get = Cover.both w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

private def left (w : Wires X Y Z) : Wires (1 :: X) Y (1 :: Z) :=
  ⟨1 :: w.xs, w.ys, 1 :: w.zs, .left w.witness,
    congrArg (1 :: ·) w.hx, w.hy, congrArg (1 :: ·) w.hz⟩

private theorem get_left (w : Wires X Y Z) :
    w.left.get = Cover.left w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

private def right (w : Wires X Y Z) : Wires X (1 :: Y) (1 :: Z) :=
  ⟨w.xs, 1 :: w.ys, 1 :: w.zs, .right w.witness,
    w.hx, congrArg (1 :: ·) w.hy, congrArg (1 :: ·) w.hz⟩

private theorem get_right (w : Wires X Y Z) :
    w.right.get = Cover.right w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

end Wires

private structure Union (x y : List Bool) where
  live : List Bool
  wires : Wires (ports x) (ports y) (ports live)
  route : ∀ t, wires.get.split (project live t) = (project x t, project y t)
  hits : ∀ {code t}, Hits code live t → Hits code x t ∧ Hits code y t

private def Union.cover {x y : List Bool} (u : Union x y) := u.wires.get

private def unite : (x y : List Bool) → Union x y
  | [], y =>
    let p := ports y
    ⟨y, ⟨[], p, p, Cover.allRight p, rfl, rfl, rfl⟩,
      fun _ => passSplit _, fun h => ⟨True.intro, h⟩⟩
  | b :: x, [] =>
    let p := ports (b :: x)
    ⟨b :: x, ⟨p, [], p, (Cover.allRight p).flip, rfl, rfl, rfl⟩, fun t => by
        exact (Cover.splitFlip (F := fun _ => Nat) _ (project (b :: x) t)).trans
          (congrArg Prod.swap (passSplit _)), fun h => ⟨h, True.intro⟩⟩
  | true :: x, true :: y =>
    let u := unite x y
    ⟨true :: u.live, u.wires.both, fun t => by
        dsimp only [ports]
        rw [Wires.get_both u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (((t 0).1, p.1), (t 0).1, p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨⟨h.1, (u.hits h.2).1⟩, h.1, (u.hits h.2).2⟩⟩
  | true :: x, false :: y =>
    let u := unite x y
    ⟨true :: u.live, u.wires.left, fun t => by
        dsimp only [ports]
        rw [Wires.get_left u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (((t 0).1, p.1), p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨⟨h.1, (u.hits h.2).1⟩, (u.hits h.2).2⟩⟩
  | false :: x, true :: y =>
    let u := unite x y
    ⟨true :: u.live, u.wires.right, fun t => by
        dsimp only [ports]
        rw [Wires.get_right u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (p.1, (t 0).1, p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨(u.hits h.2).1, h.1, (u.hits h.2).2⟩⟩
  | false :: x, false :: y =>
    let u := unite x y
    ⟨false :: u.live, u.wires, fun t => u.route (fun n => t (n+1)),
      fun h => u.hits h⟩

/-- An exit either returns a word or transfers it to a particular instruction index. -/
private abbrev Result := Option Nat × Nat

private def exit {S : Type u} : {D : Ctx S} → Targets → ExitVal V D → Result
  | [], _, z => nomatch z
  | [a], _, z => (none, pack a (ExitVal.get z))
  | a :: b :: d, t, z =>
    Sum.elim (fun v => (some (t 0).2, pack a v)) (exit (D := b :: d) (fun n => t (n+1))) z

private def pushTarget (a : Nat × Nat) (t : Targets) : Targets
  | 0 => a
  | n+1 => t n

private def Finishes (cd : CallData) (code : List Opcode) (allowed : Nat → Prop) (m : Machine)
    (bound : Nat) (r : Result) (final : Storage) : Prop :=
  match r.1 with
  | none => ∃ g, g ≤ bound ∧ Machine.EndsIn cd code allowed m g (some ([r.2], final))
  | some k =>
      ∃ g, g ≤ bound ∧ Machine.ReachesIn cd code allowed m g ⟨k, [r.2], [], 0, final⟩

variable {code : List Opcode} {cd : CallData} {pc stop n m g b : Nat}
  {allowed : Nat → Prop} {st midSt dst : Storage} {s t : List Nat} {r : Result}

private theorem Finishes.prepend
    (path : Machine.ReachesIn cd code allowed ⟨pc,s,[],0,st⟩ g ⟨stop,t,[],0,midSt⟩)
    (done : Finishes cd code allowed ⟨stop,t,[],0,midSt⟩ b r dst) :
    Finishes cd code allowed ⟨pc,s,[],0,st⟩ (g + b) r dst := by
  unfold Finishes at *
  cases e : r.1 <;> rw [e] at done
  · obtain ⟨a, le, run⟩ := done
    exact ⟨g + a, Nat.add_le_add_left le _, path.ends run⟩
  · obtain ⟨a, le, run⟩ := done
    exact ⟨g + a, Nat.add_le_add_left le _, path.trans run⟩

private theorem Finishes.weaken {a : Nat} {state : Machine}
    (done : Finishes cd code allowed state b r dst) (le : b ≤ a) : Finishes cd code allowed state a r dst := by
  unfold Finishes at *
  cases e : r.1 <;> rw [e] at done <;>
    obtain ⟨g, h, run⟩ := done <;> exact ⟨g, Nat.le_trans h le, run⟩

private theorem Finishes.mono {state : Machine} {more : Nat → Prop}
    (done : Finishes cd code allowed state b r dst) (incl : ∀ j, allowed j → more j) :
    Finishes cd code more state b r dst := by
  unfold Finishes at *
  cases e : r.1 <;> rw [e] at done <;>
    obtain ⟨g, h, run⟩ := done <;> exact ⟨g, h, run.mono incl⟩

/-- An omitted transfer leaves one word immediately before the handler.
Only the final arm can use this edge. Other transfers require a live import. -/
private def post : Bool → Option Nat
  | true => some 1
  | false => none

private structure Block (n : Nat) where
  live : List Bool
  falls : Bool
  body : Fragment n (post falls) ⟨[], ports live⟩
  gas : Nat

private def Block.Valid (x : Block n) (allowed : Nat → Prop) (s : List Nat)
    (t : Targets) (r : Result) (st final : Storage) : Prop :=
  ∀ {code pc stop}, Placed x.body code pc stop (project x.live t) →
    Hits code x.live t → (x.falls = true → (t 0).2 = stop) →
    ∀ (cd : CallData), Finishes cd code allowed ⟨pc,s,[],0,st⟩ x.gas r final

private theorem Block.Valid.mono {x : Block n} {a : Targets} {more : Nat → Prop}
    (ok : x.Valid allowed s a r st dst) (incl : ∀ j, allowed j → more j) :
    x.Valid more s a r st dst := by
  intro code pc stop p hits adj cd
  exact (ok p hits adj cd).mono incl

private def Block.before (p : Closed m n) (g : Nat) (x : Block n) : Block m :=
  ⟨x.live, x.falls, p.before x.body, g + x.gas⟩

private theorem Block.Valid.step {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid allowed t a r midSt dst) (run : ∀ cd, RunsWith p cd allowed s st t midSt g) :
    (x.before p g).Valid allowed s a r st dst := by
  intro code pc stop atPc hits adj cd
  obtain ⟨_, first, next⟩ := Placed.before atPc
  exact Finishes.prepend (run cd first) (ok next hits adj cd)

private theorem Block.Valid.before {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid allowed t a r st dst) (run : ∀ cd, Runs p cd s t g) :
    (x.before p g).Valid allowed s a r st dst :=
  ok.step (fun cd => Runs.withStorage (run cd) st)

private def Block.stopAt {l : Block n} (h : l.falls = false) :
    Fragment n none ⟨[], ports l.live⟩ :=
  (congrArg (fun b => Fragment n (post b) ⟨[], ports l.live⟩) h) ▸ l.body

private theorem Block.unstop {l : Block n} {h : l.falls = false} {i : Addresses (ports l.live)}
    (p : Placed (stopAt h) code pc stop i) : Placed l.body code pc stop i := by
  rcases l with ⟨_, f, _, _⟩
  cases f
  · exact p
  · contradiction

private def Block.branch (width : Fin 32) (l r : Block n) (closed : l.falls = false) : Block (n+1) :=
  let u := unite l.live r.live
  let test : Fragment (n+1) none ⟨[], n :: ports l.live⟩ :=
    .seq (.jumpi width) (.parallel .nil (.left (Cover.allRight _))) (stopAt closed)
  ⟨u.live, r.falls, .block test (.link (.right (Split.allRight _).flip) u.cover) r.body,
    13 + Nat.max l.gas (1 + r.gas)⟩

private theorem Block.paths {l r : Block n} {w : Fin 32} {a : Targets}
    {closed : l.falls = false}
    (p : Placed (branch w l r closed).body code pc stop (project (branch w l r closed).live a)) :
    ∃ mid dest b, jumpTarget code b = some dest ∧ nth? code dest = some .jumpdest ∧
      Placed (.jumpi (h := n) w) code pc mid (b, ⟨⟩) ∧
      Placed l.body code mid dest (project l.live a) ∧
      Placed r.body code (dest+1) stop (project r.live a) := by
  unfold branch at p
  obtain ⟨dest, b, hit, mark, pair, right⟩ := Placed.link p
  obtain ⟨mid, test, left⟩ := Placed.parallel pair
  refine ⟨mid, dest, b, hit, mark, ?_⟩
  have e := (unite l.live r.live).route a
  unfold Union.cover at test left right
  rw [e] at test left right
  dsimp only [Split.merge, Cover.split] at test left
  rw [passMerge, passSplit] at test left
  exact ⟨test, unstop left, right⟩

private theorem Block.Valid.left {l r : Block n} {a : Targets} {z : Result}
    (ok : l.Valid allowed s a z st dst) (hs : s.length = n) (w : Fin 32) (closed : l.falls = false) :
    (branch w l r closed).Valid allowed (0 :: s) a z st dst := by
  intro code pc stop p hits adj cd
  obtain ⟨_, _, _, _, _, test, arm, _⟩ := paths p
  have le : l.gas ≤ Nat.max l.gas (1 + r.gas) := by
    change l.gas ≤ if l.gas ≤ 1 + r.gas then 1 + r.gas else l.gas
    split
    · assumption
    · exact Nat.le_refl _
  have left := (unite l.live r.live).hits hits
  have path := ok arm left.1 (by rw [closed]; intro; contradiction) cd
  exact Finishes.prepend (test.runJumpiZero hs cd st) (path.weaken le)

private theorem Block.Valid.right {l r : Block n} {a : Targets} {z : Result}
    (ok : r.Valid allowed s a z st dst) (hs : s.length = n) (w : Fin 32) (closed : l.falls = false) :
    (branch w l r closed).Valid allowed (1 :: s) a z st dst := by
  intro code pc stop p hits adj cd
  obtain ⟨_, _, _, hit, mark, test, _, arm⟩ := paths p
  have le : 1 + r.gas ≤ Nat.max l.gas (1 + r.gas) := by
    change 1 + r.gas ≤ if l.gas ≤ 1 + r.gas then 1 + r.gas else l.gas
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_le (by assumption)
  have path := test.runJumpiNonzero (allowed := allowed) hs hit (x := 1) (by decide) cd st
  have step := runDest (allowed := allowed) (s := s) mark (hs.symm ▸ arm.entry) cd st
  have right := ok arm ((unite l.live r.live).hits hits).2 adj cd
  exact Finishes.prepend path ((Finishes.prepend step right).weaken le)

/-- If another arm refers to the handler it needs a JUMPDEST, even when
the last arm falls through. The earlier arm supplies its label import. -/
private def link {l j t' : List Nat} {fall b' : Bool}
    (body : Fragment n (post fall) ⟨[], 1 :: l⟩) (k : Fragment 1 (post b') ⟨[], j⟩)
    (c : Cover l j t') : Fragment n (post b') ⟨[], t'⟩ :=
  match fall, body with
  | false, x => .block x (.link (.right (Split.allRight _).flip) c) k
  | true, x => .seq x (.link (.right (Split.allRight _).flip) c) (.seq .jumpdest .label k)

private theorem linkPaths {l j t' : List Nat} {fall b' : Bool} {i : Addresses t'}
    {body : Fragment n (post fall) ⟨[], 1 :: l⟩} {k : Fragment 1 (post b') ⟨[], j⟩}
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

private def Block.bind {l : List Bool} {fall : Bool}
    (body : Fragment n (post fall) ⟨[], 1 :: ports l⟩) (g : Nat) (k : Block 1) : Block n :=
  let u := unite l k.live
  ⟨u.live, k.falls, link body k.body u.cover, g + (1 + k.gas)⟩

/-- The bound exit starts the handler in the body's final storage.
Every outer exit bypasses the handler with that same storage. -/
private def Continue {S : Type u} {A : Ty S} {D : Ctx S}
    (allowed : Nat → Prop) (k : Block 1) (a : Targets) (out : ExitVal V (A :: D)) (z : ExitVal V D)
    (midSt dst : Storage) : Prop :=
  Sum.elim (fun x => k.Valid allowed [pack A x] a (exit (D := D) a z) midSt dst)
    (fun y => z = y ∧ dst = midSt) out

private theorem Block.bindValid {l : List Bool} {fall : Bool}
    {body : Fragment n (post fall) ⟨[], 1 :: ports l⟩}
    {k : Block 1} {S : Type u} {A B : Ty S} {D : Ctx S} {out : ExitVal V (A :: B :: D)}
    {z : ExitVal V (B :: D)} {a : Targets}
    (first : ∀ b, (Block.mk (true :: l) fall body g).Valid allowed s (pushTarget b a)
      (exit (D := A :: B :: D) (pushTarget b a) out) st midSt)
    (next : Continue (A := A) (D := B :: D) allowed k a out z midSt dst) :
    (bind (l := l) body g k).Valid allowed s a (exit (D := B :: D) a z) st dst := by
  intro code pc stop p hits adj cd
  unfold bind at p
  obtain ⟨mid, b, hit, mark, left, right⟩ := linkPaths p
  unfold Union.cover at left right
  rw [(unite l k.live).route a] at left right
  obtain ⟨hl, hr⟩ := (unite l k.live).hits hits
  have run := first (b, mid) left ⟨hit, hl⟩ (fun _ => rfl) cd
  cases out with
  | inl x =>
    obtain ⟨gas, le, path⟩ := run
    have step := runDest (allowed := allowed) (s := [pack A x]) mark (show 1 ≤ 1024 by decide) cd midSt
    have done := Finishes.prepend step (next right hr adj cd)
    exact (Finishes.prepend path done).weaken (Nat.add_le_add_right le _)
  | inr y =>
    obtain ⟨rfl, rfl⟩ := next
    exact run.weaken (Nat.le_add_right _ _)

/-- An adjacent handler with no explicit jumps needs no marker. -/
private def Block.inlineAt {l : List Bool} (body : Fragment n (some 1) ⟨[], ports l⟩)
    (g : Nat) (k : Block 1) : Block n :=
  let u := unite l k.live
  ⟨u.live, k.falls, .seq body (.parallel .nil u.cover) k.body, g + k.gas⟩

private theorem Block.inlineValid {l : List Bool} {body : Fragment n (some 1) ⟨[], ports l⟩}
    {k : Block 1} {S : Type u} {A B : Ty S} {D : Ctx S} {out : ExitVal V (A :: B :: D)}
    {z : ExitVal V (B :: D)} {a : Targets}
    (first : ∀ b, (Block.mk (false :: l) true body g).Valid allowed s (pushTarget b a)
      (exit (D := A :: B :: D) (pushTarget b a) out) st midSt)
    (next : Continue (A := A) (D := B :: D) allowed k a out z midSt dst) :
    (inlineAt (l := l) body g k).Valid allowed s a (exit (D := B :: D) a z) st dst := by
  intro code pc stop p hits adj cd
  unfold inlineAt at p
  obtain ⟨mid, left, right⟩ := Placed.parallel p
  unfold Union.cover at left right
  rw [(unite l k.live).route a] at left right
  obtain ⟨hl, hr⟩ := (unite l k.live).hits hits
  have run := first (0, mid) left hl (fun _ => rfl) cd
  cases out with
  | inl x =>
    obtain ⟨gas, le, path⟩ := run
    exact (Finishes.prepend path (next right hr adj cd)).weaken (Nat.add_le_add_right le _)
  | inr y =>
    obtain ⟨rfl, rfl⟩ := next
    exact run.weaken (Nat.le_add_right _ _)

/-! ## Occurrence environments and pure cuts -/

/-- Serialize input occurrences in the calling convention used by cuts. -/
def stack {S : Type u} {Γ : Ctx S} (ρ : Env V Γ) : List Nat :=
  words (All.map pack ρ)

private theorem height {S : Type u} {Γ : Ctx S} (ρ : Env V Γ) : (stack ρ).length = Γ.length :=
  words_length _

/-- A successful run determines the resource transition. The proof chooses
one target store for all placements, calldata and label environments. -/
private def Implements (rt : Runtime L R E) (b : Block n) (s : List Nat) {D : Ctx L.Base}
    (f : Container.Free (Eff L V) (ExitVal V D)) : Prop :=
  ∀ {sent z sent' st}, rt.machine.run f sent = .inr (z, sent') → rt.Refines sent st →
    ∃ st', rt.Refines sent' st' ∧ rt.Change sent sent' st st' ∧
      ∀ a, b.Valid (rt.Allowed sent) s a (exit (D := D) a z) st st'

private theorem Implements.pure {x : Block n} {z : ExitVal V D}
    (ok : ∀ a st allowed, x.Valid allowed s a (exit (D := D) a z) st st) :
    Implements rt x s (D := D) (.pure z) := by
  intro sent y sent' st run ref
  change Sum.inr (z, sent) = (Sum.inr (y, sent') : E ⊕ _) at run
  cases run
  exact ⟨st, ref, rt.refl, fun a => @ok a st (rt.Allowed sent)⟩

private theorem Implements.prepend {x : Block n} {f : Container.Free (Eff L V) (ExitVal V D)}
    {p : Closed m n} (ok : Implements rt x t (D := D) f) (run : ∀ cd, Runs p cd s t g) :
    Implements rt (x.before p g) s (D := D) f := by
  intro sent y sent' st h ref
  obtain ⟨st', ref', change, done⟩ := ok h ref
  exact ⟨st', ref', change, fun a => Block.Valid.before (done a) run⟩

private structure Lowered (rt : Runtime L R E) (Γ D : Ctx L.Base)
    (f : Env V Γ → Container.Free (Eff L V) (ExitVal V D)) where
  block : Block Γ.length
  sound : ∀ ρ, Implements rt block (stack ρ) (D := D) (f ρ)

private def Lowered.prepend {f : Env V Δ → Container.Free (Eff L V) (ExitVal V D)}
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
    (args : Args A) (k : Block (Δ.length + args.width)) (x : Block Θ.length) : Prop :=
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
    dsimp only [Cover.split, Args.push] at h
    rw [e] at h
    exact @h
  | both w =>
    cases w.emptyLeftInv
    refine some ⟨k.before (.dup ⟨0, by decide⟩ (Nat.succ_pos _)) 3, ?_⟩
    intro ρ allowed a z st dst h
    have e := w.splitEmptyLeft ρ.2
    change (w.split ρ.2).2 = ρ.2 at e
    dsimp only [Cover.split, Args.push] at h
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
    Feeds ops q u.2.1 .word m b → Feeds ops (.pair p v q) w .pair k b := by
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
    (args : Args A) → (k : Block (Δ.length + args.width)) →
    ({x // Feeds ops p w args k x} → Search α) → Search α
  | _, _, _, _, .var, w, .word, k, done =>
    match variableCut ops w k with
    | some x => .more fun _ => done x
    | none => .done none
  | _, _, _, _, .var, _, .unit, _, _ => .done none
  | _, _, _, _, .var, _, .pair, _, _ => .done none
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
  | _, _, _, _, .prim _ _, _, .pair, _, _ => .done none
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
  | .tensor A B, _, _, _, .pair p v q, w, .pair, k, done =>
    if singleSlot A && singleSlot B then
      let u := v.flip.assoc w
      .more fun _ => producer compiler p (.right (x := B) u.2.2) .word k fun x =>
        .more fun _ => producer compiler q u.2.1 .word x.val fun y =>
          .more fun _ => done ⟨y.val, pairFeeds p v q w k x.property y.property⟩
    else .done none

/-! ## Transfers and handlers -/

/-- An outer exit always needs an explicit transfer or a return. -/
private def outer (rt : Runtime L R E) (w : Fin 32) {A : Ty L.Base} :
    {D : Ctx L.Base} → (i : Elem A D) →
    {x : Lowered rt [A] D (fun ρ => .pure (ExitVal.inject i ρ.1)) // x.block.falls = false}
  | [_], .here =>
    ⟨⟨⟨[], false, returnWord, 13⟩, by
      intro ρ; apply Implements.pure; intro a st allowed code pc stop p hits adj cd
      exact ⟨13, Nat.le_refl _, runReturn p cd st _⟩⟩, rfl⟩
  | _ :: _ :: _, .here =>
    ⟨⟨⟨[true], false, .jump w, 11⟩, by
      intro ρ; apply Implements.pure; intro a st allowed code pc stop p h adj cd
      exact ⟨11, Nat.le_refl _, p.runJump (s := [pack A ρ.1]) rfl h.1 cd st⟩⟩, rfl⟩
  | [_], .there i => i.ofNil
  | _ :: _ :: _, .there i =>
    let sub := outer rt w i
    ⟨⟨⟨false :: sub.val.block.live, sub.val.block.falls, sub.val.block.body, sub.val.block.gas⟩,
      fun ρ => by
        intro sent z sent' st run ref
        change Sum.inr (Sum.inr (ExitVal.inject i ρ.1), sent) = (Sum.inr (z, sent') : E ⊕ _) at run
        cases run
        obtain ⟨st', ref', change, done⟩ := sub.val.sound ρ (sent := sent) rfl ref
        refine ⟨st', ref', change, ?_⟩
        intro a code pc stop p h _
        exact done (fun n => a (n+1)) p h
          (fun e => False.elim (Bool.noConfusion (sub.property.symm.trans e)))⟩, sub.property⟩

set_option backward.match.sparseCases false in
/-- Only the head of the current join can be adjacent. -/
private def transfer (rt : Runtime L R E) (w : Fin 32) {A : Ty L.Base} :
    {D : Ctx L.Base} → (i : Elem A D) → Bool →
    Lowered rt [A] D (fun ρ => .pure (ExitVal.inject i ρ.1))
  | _ :: _ :: _, .here, true =>
    ⟨⟨[false], true, .skip, 0⟩, by
      intro ρ
      apply Implements.pure
      intro a st allowed code pc stop p _ adj cd
      have eq : (a 0).2 = pc := (adj rfl).trans (Placed.skip p).symm
      refine ⟨0, Nat.le_refl _, ?_⟩
      change Machine.ReachesIn _ _ allowed _ _ ⟨(a 0).2, [pack A ρ.1], [], 0, st⟩
      rw [eq]
      exact .refl _⟩
  | _, i, _ => (outer rt w i).val

private abbrev Tree (L : Sig) (D : Ctx L.Base) :=
  Container.Free (Eff L V) (ExitVal V D)

/-- Both label layouts compose the same simulation. A bypass retains
the body's state. A resumption threads it through the handler. -/
private theorem Implements.bind {D : Ctx L.Base} {d : Tree L (A :: D)}
    {f : Val V A → Tree L D} {body result : Block n} {k : Block 1}
    (x : Implements rt body s (D := A :: D) d)
    (handler : ∀ y, Implements rt k [pack A y] (D := D) (f y))
    (glue : ∀ {out z st midSt dst} {a : Targets} {allowed : Nat → Prop},
      (∀ b, body.Valid allowed s (pushTarget b a)
        (exit (D := A :: D) (pushTarget b a) out) st midSt) →
      Continue (A := A) (D := D) allowed k a out z midSt dst →
      result.Valid allowed s a (exit (D := D) a z) st dst) :
    Implements rt result s (D := D) (d.bind (Sum.elim f .pure)) := by
  intro sent z sent' st run ref
  rw [Container.Machine.runBind] at run
  cases e : rt.machine.run d sent with
  | inl err => rw [e] at run; cases run
  | inr v =>
    obtain ⟨out, mid⟩ := v
    obtain ⟨midSt, midRef, left, first⟩ := x e ref
    rw [e] at run
    cases out with
    | inl y =>
      obtain ⟨dst, last, right, done⟩ := handler y (sent := mid) run midRef
      exact ⟨dst, last, rt.trans left right, fun a =>
        @glue (.inl y) _ st midSt dst a (rt.Allowed sent) (fun b => @first (pushTarget b a))
          (Block.Valid.mono (done a) (rt.allowedMono left))⟩
    | inr z' =>
      change Sum.inr (z', mid) = (Sum.inr (z, sent') : E ⊕ _) at run
      cases run
      exact ⟨midSt, midRef, left, fun a =>
        @glue (.inr z) _ st midSt midSt a (rt.Allowed sent) (fun b => @first (pushTarget b a))
          (And.intro rfl rfl)⟩

private def handle {d : Env V Γ → Tree L (A :: B :: D)}
    {f : Env V [A] → Tree L (B :: D)}
    (x : Lowered rt Γ (A :: B :: D) d) (k : Lowered rt [A] (B :: D) f) :
    Option (Lowered rt Γ (B :: D) (fun ρ =>
      (d ρ).bind (Sum.elim (fun v => f (v, ⟨⟩)) .pure))) :=
  match x with
  | ⟨⟨true :: l, _, body, gas⟩, sound⟩ =>
    some ⟨Block.bind (l := l) body gas k.block, fun ρ =>
      Implements.bind (f := fun v => f (v, ⟨⟩)) (sound ρ) (fun v => k.sound (v, ⟨⟩))
        (fun first next => Block.bindValid (l := l) (B := B) (D := D) first next)⟩
  | ⟨⟨false :: l, true, body, gas⟩, sound⟩ =>
    some ⟨Block.inlineAt (l := l) body gas k.block, fun ρ =>
      Implements.bind (f := fun v => f (v, ⟨⟩)) (sound ρ) (fun v => k.sound (v, ⟨⟩))
        (fun first next => Block.inlineValid (l := l) (B := B) (D := D) first next)⟩
  | ⟨⟨[], _, _, _⟩, _⟩ | ⟨⟨false :: _, false, _, _⟩, _⟩ => none

private def joinCut {d : Env V Γ → Tree L (A :: D)}
    {f : Env V (A :: Δ) → Tree L D}
    (w : Cover Γ Δ Θ) (x : Lowered rt Γ (A :: D) d) (k : Lowered rt (A :: Δ) D f) :
    Option (Lowered rt Θ D (fun ρ =>
      (d (w.split ρ).1).bind (Sum.elim (fun v => f (v, (w.split ρ).2)) .pure))) := by
  cases Δ with
  | cons => exact none
  | nil =>
    cases D with
    | nil => exact none
    | cons B D =>
      cases w.emptyRightInv
      exact (handle x k).map fun z => ⟨z.block, fun ρ => by
        have h := w.splitEmptyRight ρ
        change (w.split ρ).1 = ρ at h
        rw [h]
        exact @z.sound ρ⟩

/-- Defer materializing a discarded argument until the enclosing rule
knows whether it even occupies a stack slot. JUMPI consumes the tag, so
the two unit arms need no PUSH/POP when the payload is unused. -/
private inductive Demand (rt : Runtime L R E) (A : Ty L.Base) (Γ D : Ctx L.Base)
    (f : Env V (A :: Γ) → Tree L D) where
  | use (c : Lowered rt (A :: Γ) D f)
  | discard (block : Block Γ.length)
      (sound : ∀ v ρ, Implements rt block (stack ρ) (D := D) (f (v, ρ)))

private def Demand.receive
    {f : Env V (A :: Γ) → Tree L D} :
    Demand rt A Γ D f → Lowered rt (A :: Γ) D f
  | .use c => c
  | .discard b h => ⟨b.before .pop 2, fun ρ =>
      Implements.prepend (h ρ.1 ρ.2) (fun _ => Runs.pop (height ρ.2))⟩

private def Demand.unitArm
    {f : Env V (.one :: Γ) → Tree L D} :
    Demand rt .one Γ D f → Lowered rt Γ D (fun ρ => f (⟨⟩, ρ))
  | .use c => c.prepend .push0 2 (fun ρ => (⟨⟩, ρ)) (fun ρ _ => Runs.push0 (height ρ))
  | .discard b h => ⟨b, h ⟨⟩⟩

/-- After JUMPI consumes the tag, each arm removes exactly the slots used
only by its sibling. Shared slots keep their relative order on both paths. -/
private def Lowered.restrict {f : Env V Γ → Tree L D}
    (c : Lowered rt Γ D f) (t : Thin Γ Θ) :
    Option (Lowered rt Θ D (fun ρ => f (t.select ρ))) := do
  let q ← trim 0 t
  return c.prepend q.project q.gas t.select (fun ρ cd => by
    intro _ _ _ st placed
    have run := q.run cd (All.map pack ρ) st placed
    rw [mapThin] at run
    exact run)

private def choice
    {f : Env V (A :: Γ) → Tree L D} {g : Env V (B :: Δ) → Tree L D}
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
      | true => exact none
      | false =>
        refine some (.use ⟨Block.branch w a.block b.block h, ?_⟩)
        rintro ⟨v | v, ρ⟩ sent z sent' st run ref
        · change rt.machine.run (f (v, (c.split ρ).1)) sent = _ at run
          rw [← c.selectLeft ρ] at run
          obtain ⟨st', ref', ok, done⟩ := a.sound ρ run ref
          exact ⟨st', ref', ok, fun t => Block.Valid.left (done t) (height ρ) w h⟩
        · change rt.machine.run (g (v, (c.split ρ).2)) sent = _ at run
          rw [← c.selectRight ρ] at run
          obtain ⟨st', ref', ok, done⟩ := b.sound ρ run ref
          exact ⟨st', ref', ok, fun t => Block.Valid.right (done t) (height ρ) w h⟩
    | _ => exact none
  | _ => exact none

private def Demand.after {f : Env V (A :: Γ) → Tree L D}
    (k : Demand rt A Γ D f) : (r : Reply A) →
    {b : Block (Γ.length + r.width) // ∀ x ρ,
      Implements rt b (r.push x (stack ρ)) (D := D) (f (x, ρ))} := by
  intro r
  cases r with
  | word => exact ⟨k.receive.block, fun x ρ => k.receive.sound (x, ρ)⟩
  | unit => exact ⟨k.unitArm.block, fun _ ρ => k.unitArm.sound ρ⟩

private theorem Implements.request {op : L.Eff A B} (u : EffectCode rt op n)
    {k : Block (n + u.reply.width)} {f : Val V B → Tree L D} (x : Val V A)
    (len : s.length = n)
    (h : ∀ y, Implements rt k (u.reply.push y s) (D := D) (f y)) :
    Implements rt (k.before u.code u.gas) (u.args.push x s) (D := D)
      (.request ⟨op, x⟩ f) := by
  intro sent z sent' st run ref
  rw [← Container.Machine.execEqRun, Container.Machine.exec] at run
  cases step : rt.machine (⟨op, x⟩, sent) with
  | inl err => rw [step] at run; cases run
  | inr pair =>
    obtain ⟨y, mid⟩ := pair
    rw [step] at run
    change rt.machine.exec (f y) mid = .inr (z, sent') at run
    rw [Container.Machine.execEqRun] at run
    obtain ⟨midSt, midRef, first, path⟩ := u.sound x step ref
    obtain ⟨dst, last, second, done⟩ := h y (sent := mid) run midRef
    exact ⟨dst, last, rt.trans first second, fun a =>
      Block.Valid.step (Block.Valid.mono (done a) (rt.allowedMono first)) fun cd => path cd s len⟩

private def feed {p : Producer L A Γ} {w : Cover Γ Δ Θ} {args : Args A}
    {k : Block (Δ.length + args.width)}
    (x : {x // Feeds ops p w args k x})
    (f : Env V Θ → Tree L D)
    (ok : ∀ ρ, Implements rt k
      (args.push (p.evalVal V ops (w.split ρ).1) (stack (w.split ρ).2)) (D := D) (f ρ)) :
    Lowered rt Θ D f :=
  ⟨x.val, fun ρ => by
    intro sent z sent' st run ref
    obtain ⟨dst, ref', change, done⟩ := ok ρ run ref
    exact ⟨dst, ref', change, fun a => x.property ρ (rt.Allowed sent) a _ st dst (done a)⟩⟩

private def resume {α β : Type} (k : β → Search α) : Option β → Search α
  | none => .done none
  | some x => .more fun _ => k x

mutual
  private def consumer {α : Type} (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (width : Fin 32) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      (ha : k.isAcyclic) → Bool → (Demand rt A Γ D (fun ρ => k.evalFree V ops ha ρ.2 ρ.1) → Search α) → Search α
    | _, _, _, .covar i, _, adj, done =>
      .more fun _ => done (.use (transfer rt width i adj))
    | _, _, _, .muTilde d, ha, adj, done => .more fun _ =>
      command compiler effects width d ha adj fun x => .more fun _ => done (.use x)
    | _, _, _, .drop d, ha, adj, done => .more fun _ =>
      command compiler effects width d ha adj fun x => .more fun _ =>
        done (.discard x.block (fun _ ρ => x.sound ρ))
    | _, _, _, .caseSum l c r, ha, adj, done => .more fun _ =>
      consumer compiler effects width l ha.1 false fun a => .more fun _ =>
        consumer compiler effects width r ha.2 adj fun b => resume done (choice width a c b)
    | _, _, _, .absurd, _, _, _ | _, _, _, .split _, _, _, _ => .done none

  private def command {α : Type} (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (width : Fin 32) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) →
      (ha : d.isAcyclic) → Bool → (Lowered rt Γ D (d.evalFree V ops ha) → Search α) → Search α
    | _, _, .cut p w k, ha, adj, done => .more fun _ =>
      consumer compiler effects width k ha adj fun target =>
        let c := target.receive
        .more fun _ => producer compiler p w .word c.block fun x => .more fun _ =>
          done (feed x _ (fun ρ => c.sound (p.evalVal V ops (w.split ρ).1, (w.split ρ).2)))
    | _, _, .join d w k, ha, adj, done => .more fun _ =>
      command compiler effects width d ha.1 true fun x => .more fun _ =>
        consumer compiler effects width k ha.2 adj fun y => resume done (joinCut w x y.receive)
    | _, _, .loop _ _, _, _, _ => .done none
    | _, _, .perform (B := B) op p w k, ha, adj, done =>
      if singleSlot B then
        match effects op _ with
        | none => .done none
        | some u => .more fun _ =>
          consumer compiler effects width k ha adj fun target =>
            let c := target.after u.reply
            .more fun _ => producer compiler p w u.args (c.val.before u.code u.gas) fun x =>
              .more fun _ => done (feed x _ fun ρ =>
                Implements.request u _ (height (w.split ρ).2) (fun y => c.property y (w.split ρ).2))
      else .done none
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
    ∃ g, g ≤ gas ∧ Machine.EndsIn cd code (fun _ => False) ⟨0, [], [], 0, st⟩ g
      (some ([answer cd], st))

/-- Forget the empty access bound when only the returned word and store matter. -/
theorem Program.sound {answer : CallData → Nat} (p : Program answer)
    (ok : assemble p.fragment = some code) (cd : CallData) (st : Storage) :
    ∃ g, g ≤ p.gas ∧ Machine.Ends cd code ⟨0, [], [], 0, st⟩ g (some ([answer cd], st)) := by
  obtain ⟨g, le, run⟩ := p.confined ok cd st
  exact ⟨g, le, run.toEnds⟩

/-- The compilation certificate is indexed by the source interaction tree.
Only the fragment and gas bound are retained at runtime. -/
structure StateProgram (rt : Runtime L R E)
    (f : CallData → Container.Free (Eff L V) (Nat ⊕ PEmpty.{1})) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Nat
  sound : ∀ {code}, assemble fragment = some code → ∀ cd {sent z sent' st},
    rt.machine.run (f cd) sent = .inr (z, sent') → rt.Refines sent st →
    ∃ g st', g ≤ gas ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], [], 0, st⟩ g
      (some ([Sum.elim id PEmpty.elim z], st')) ∧
      rt.Refines sent' st' ∧ rt.Change sent sent' st st'

/-- Lift local simulation over the original caller frame. The final whole
is obtained from the machine's locality witness for this same run. -/
theorem StateProgram.framed [PRSA R] {Bad : E → Type b}
    {f : CallData → Container.Free (Eff L V) (Nat ⊕ PEmpty.{1})}
    (p : StateProgram rt f) (law : Framing rt Bad) (asm : assemble p.fragment = some code)
    (cd : CallData) {sent frame whole sent' : R} (σ : PRSA.Sep sent frame whole)
    (st : Storage) (ref : rt.Refines whole st) {z}
    (run : rt.machine.run (f cd) sent = .inr (z, sent')) :
    ∃ g st' whole', g ≤ p.gas ∧ Machine.EndsIn cd code (rt.Allowed sent) ⟨0, [], [], 0, st⟩ g
      (some ([Sum.elim id PEmpty.elim z], st')) ∧ rt.Refines sent' st' ∧
      rt.Refines whole' st' ∧ (∀ j, law.Untouched sent j → st' j = st j) ∧
      rt.machine.run (f cd) whole = .inr (z, whole') ∧ Nonempty (PRSA.Sep sent' frame whole') := by
  obtain ⟨g, dst, le, ends, ref', ch⟩ := p.sound asm cd run (law.restrict σ ref)
  have localRun := Container.Machine.Local.run law.locality (f cd) σ
  rw [run] at localRun
  let out : Container.LocalStep frame (z, sent') (rt.machine.run (f cd) whole) := localRun.down
  exact ⟨g, dst, out.whole, le, ends, ref', law.rejoin σ out.sep ref ref' ch,
    law.preserves ch, out.eq, ⟨out.sep⟩⟩

private def close (b : Block 0) (f : CallData → Container.Free (Eff L V) (Nat ⊕ PEmpty.{1}))
    (sound : ∀ {code}, Placed b.body code 0 code.length (project b.live (fun _ => (0, 0))) →
      Hits code b.live (fun _ => (0, 0)) → b.falls = false → ∀ cd {sent z sent' st},
      rt.machine.run (f cd) sent = .inr (z, sent') → rt.Refines sent st →
      ∃ st', rt.Refines sent' st' ∧ rt.Change sent sent' st st' ∧
        Finishes cd code (rt.Allowed sent) ⟨0,[],[],0,st⟩ b.gas (none, Sum.elim id PEmpty.elim z) st') :
    Option (StateProgram rt f) := by
  rcases b with ⟨mask, fall, body, gas⟩
  cases mask with
  | cons => exact none
  | nil =>
    cases fall with
    | true => exact none
    | false =>
      refine some ⟨body, gas, ?_⟩
      intro code asm cd sent z sent' st run ref
      obtain ⟨dst, ref', ch, g, le, path⟩ := sound (assemble_placed asm) True.intro rfl cd run ref
      exact ⟨g, dst, le, path, ref', ch⟩

/-- Lower an acyclic single-word-returning command against the supplied
primitive contracts. Acyclicity is erased. Unsupported syntax, live exits
and fall-through fail closed. -/
def compileState (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (width : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L [.base a] Γ) (ha : d.isAcyclic) :
    Option (StateProgram rt (fun cd => d.evalFree V ops ha (input.read cd))) := do
  guard (Γ.all singleSlot)
  let x ← (command compiler effects width d ha false (fun x => .done (some x))).run
  let b := x.block.before input.code input.gas
  close b _ (by
    intro code p hits adj cd sent z sent' st run ref
    obtain ⟨_, start, body⟩ := Placed.before p
    obtain ⟨dst, ref', ch, done⟩ := x.sound (input.read cd) run ref
    exact ⟨dst, ref', ch, Finishes.prepend (Runs.withStorage (input.sound cd) st start)
      (done (fun _ => (0, 0)) body hits
        (by change x.block.falls = false at adj; rw [adj]; intro; contradiction) cd)⟩)

private def silent (L : Sig) : Runtime L Unit Unit where
  machine := fun _ => .inl ()
  Refines := fun _ _ => True
  Change := fun _ _ s t => t = s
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
      Machine.Ends cd code ⟨0, [], [], 0, st⟩ g
        (some ([ExitVal.get (d.runPure V ops hd (input.read cd))], st)) := by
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
        then 1 else 0],[],0,st⟩ at run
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
