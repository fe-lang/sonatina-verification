import Backend.Evm.Steps
import Sonatina.Sequent

/-!
# Compiling pure sequents to co-contextual bytecode

The input stack follows the order of occurrences in the source context.
A cut brings the selected argument to the top. A join binds the first
exit of its body to a single emitted handler. The remaining exits keep
their original destinations. Each recursive result contains typed code,
a gas bound and an erased proof about that code in any enclosing layout.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u p e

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
syntax. Only `singleSlot` types may enter through the ABI or a producer.
No tensor representation or general sum payload is inferred. -/
def pack {B : Type u} (A : Ty B) : Val V A → Nat :=
  match A with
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

private def Finishes (cd : CallData) (code : List Opcode) (m : Machine)
    (bound : Nat) (r : Result) : Prop :=
  match r.1 with
  | none => ∃ g, g ≤ bound ∧ Machine.Ends cd code m g (some ([r.2], m.storage))
  | some k =>
      ∃ g, g ≤ bound ∧ Machine.Reaches cd code m g ⟨k, [r.2], [], 0, m.storage⟩

variable {code : List Opcode} {cd : CallData} {pc stop n m g b : Nat}
  {st : Nat → Nat} {s t : List Nat} {r : Result}

private theorem Finishes.prepend
    (path : Machine.Reaches cd code ⟨pc,s,[],0,st⟩ g ⟨stop,t,[],0,st⟩)
    (done : Finishes cd code ⟨stop,t,[],0,st⟩ b r) :
    Finishes cd code ⟨pc,s,[],0,st⟩ (g + b) r := by
  unfold Finishes at *
  cases e : r.1 <;> rw [e] at done
  · obtain ⟨a, le, run⟩ := done
    exact ⟨g + a, Nat.add_le_add_left le _, path.ends run⟩
  · obtain ⟨a, le, run⟩ := done
    exact ⟨g + a, Nat.add_le_add_left le _, path.trans run⟩

private theorem Finishes.weaken {a : Nat} {state : Machine}
    (done : Finishes cd code state b r) (le : b ≤ a) : Finishes cd code state a r := by
  unfold Finishes at *
  cases e : r.1 <;> rw [e] at done <;>
    obtain ⟨g, h, run⟩ := done <;> exact ⟨g, Nat.le_trans h le, run⟩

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

private def Block.Valid (x : Block n) (s : List Nat) (t : Targets) (r : Result) : Prop :=
  ∀ {code pc stop}, Placed x.body code pc stop (project x.live t) →
    Hits code x.live t → (x.falls = true → (t 0).2 = stop) →
    ∀ (cd : CallData) (st : Nat → Nat), Finishes cd code ⟨pc,s,[],0,st⟩ x.gas r

private def Block.before (p : Closed m n) (g : Nat) (x : Block n) : Block m :=
  ⟨x.live, x.falls, p.before x.body, g + x.gas⟩

private theorem Block.Valid.before {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid t a r) (run : ∀ cd, Runs p cd s t g) : (x.before p g).Valid s a r := by
  intro code pc stop atPc hits adj cd st
  obtain ⟨_, first, next⟩ := Placed.before atPc
  exact Finishes.prepend (run cd st first) (ok next hits adj cd st)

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
    (ok : l.Valid s a z) (hs : s.length = n) (w : Fin 32) (closed : l.falls = false) :
    (branch w l r closed).Valid (0 :: s) a z := by
  intro code pc stop p hits adj cd st
  obtain ⟨_, _, _, _, _, test, arm, _⟩ := paths p
  have le : l.gas ≤ Nat.max l.gas (1 + r.gas) := by
    change l.gas ≤ if l.gas ≤ 1 + r.gas then 1 + r.gas else l.gas
    split
    · assumption
    · exact Nat.le_refl _
  have left := (unite l.live r.live).hits hits
  have path := ok arm left.1 (by rw [closed]; intro; contradiction) cd st
  exact Finishes.prepend (test.runJumpiZero hs cd st) (path.weaken le)

private theorem Block.Valid.right {l r : Block n} {a : Targets} {z : Result}
    (ok : r.Valid s a z) (hs : s.length = n) (w : Fin 32) (closed : l.falls = false) :
    (branch w l r closed).Valid (1 :: s) a z := by
  intro code pc stop p hits adj cd st
  obtain ⟨_, _, _, hit, mark, test, _, arm⟩ := paths p
  have le : 1 + r.gas ≤ Nat.max l.gas (1 + r.gas) := by
    change 1 + r.gas ≤ if l.gas ≤ 1 + r.gas then 1 + r.gas else l.gas
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_le (by assumption)
  have path := test.runJumpiNonzero hs hit (x := 1) (by decide) cd st
  have step := runDest (s := s) mark (hs.symm ▸ arm.entry) cd st
  have right := ok arm ((unite l.live r.live).hits hits).2 adj cd st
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

private theorem Block.bindValid {l : List Bool} {fall : Bool}
    {body : Fragment n (post fall) ⟨[], 1 :: ports l⟩}
    {k : Block 1} {S : Type u} {A B : Ty S} {D : Ctx S} {out : ExitVal V (A :: B :: D)}
    {f : Val V A → ExitVal V (B :: D)} {a : Targets}
    (first : ∀ b, (Block.mk (true :: l) fall body g).Valid s (pushTarget b a)
      (exit (D := A :: B :: D) (pushTarget b a) out))
    (next : ∀ x, k.Valid [pack A x] a (exit (D := B :: D) a (f x))) :
    (bind (l := l) body g k).Valid s a (exit (D := B :: D) a (Sum.elim f id out)) := by
  intro code pc stop p hits adj cd st
  unfold bind at p
  obtain ⟨mid, b, hit, mark, left, right⟩ := linkPaths p
  unfold Union.cover at left right
  rw [(unite l k.live).route a] at left right
  obtain ⟨hl, hr⟩ := (unite l k.live).hits hits
  have run := first (b, mid) left ⟨hit, hl⟩ (fun _ => rfl) cd st
  cases out with
  | inl x =>
    obtain ⟨gas, le, path⟩ := run
    have step := runDest (s := [pack A x]) mark (show 1 ≤ 1024 by decide) cd st
    have done := Finishes.prepend step (next x right hr adj cd st)
    exact (Finishes.prepend path done).weaken (Nat.add_le_add_right le _)
  | inr y => exact run.weaken (Nat.le_add_right _ _)

/-- An adjacent handler with no explicit jumps needs no marker. -/
private def Block.inlineAt {l : List Bool} (body : Fragment n (some 1) ⟨[], ports l⟩)
    (g : Nat) (k : Block 1) : Block n :=
  let u := unite l k.live
  ⟨u.live, k.falls, .seq body (.parallel .nil u.cover) k.body, g + k.gas⟩

private theorem Block.inlineValid {l : List Bool} {body : Fragment n (some 1) ⟨[], ports l⟩}
    {k : Block 1} {S : Type u} {A B : Ty S} {D : Ctx S} {out : ExitVal V (A :: B :: D)}
    {f : Val V A → ExitVal V (B :: D)} {a : Targets}
    (first : ∀ b, (Block.mk (false :: l) true body g).Valid s (pushTarget b a)
      (exit (D := A :: B :: D) (pushTarget b a) out))
    (next : ∀ x, k.Valid [pack A x] a (exit (D := B :: D) a (f x))) :
    (inlineAt (l := l) body g k).Valid s a (exit (D := B :: D) a (Sum.elim f id out)) := by
  intro code pc stop p hits adj cd st
  unfold inlineAt at p
  obtain ⟨mid, left, right⟩ := Placed.parallel p
  unfold Union.cover at left right
  rw [(unite l k.live).route a] at left right
  obtain ⟨hl, hr⟩ := (unite l k.live).hits hits
  have run := first (0, mid) left hl (fun _ => rfl) cd st
  cases out with
  | inl x =>
    obtain ⟨gas, le, path⟩ := run
    exact (Finishes.prepend path (next x right hr adj cd st)).weaken (Nat.add_le_add_right le _)
  | inr y => exact run.weaken (Nat.le_add_right _ _)

/-! ## Occurrence environments and pure cuts -/

/-- Serialize input occurrences in the calling convention used by cuts. -/
def stack {S : Type u} {Γ : Ctx S} (ρ : Env V Γ) : List Nat :=
  words (All.map pack ρ)

private theorem height {S : Type u} {Γ : Ctx S} (ρ : Env V Γ) : (stack ρ).length = Γ.length :=
  words_length _

private structure Lowered {S : Type u} (Γ D : Ctx S) (f : Env V Γ → ExitVal V D) where
  block : Block Γ.length
  sound : ∀ ρ a, block.Valid (stack ρ) a (exit (D := D) a (f ρ))

private def Lowered.prepend {S : Type u} {Γ Δ D : Ctx S} {f : Env V Δ → ExitVal V D}
    (c : Lowered Δ D f) (p : Closed Γ.length Δ.length) (g : Nat) (φ : Env V Γ → Env V Δ)
    (sound : ∀ ρ cd, Runs p cd (stack ρ) (stack (φ ρ)) g) : Lowered Γ D (fun ρ => f (φ ρ)) :=
  ⟨c.block.before p g, fun ρ a => Block.Valid.before (c.sound (φ ρ) a) (sound ρ)⟩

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
    (k : Block (Δ.length+1)) (x : Block Θ.length) : Prop :=
  ∀ (ρ : Env V Θ) a z,
    k.Valid (pack A (p.evalVal V ops (w.split ρ).1) :: stack (w.split ρ).2) a z →
    x.Valid (stack ρ) a z

private def variableCut (ops : PureOp L V) (w : Cover [A] Δ Θ) (k : Block (Δ.length+1)) :
    Option {x // Feeds ops .var w k x} := by
  cases w with
  | left w =>
    cases w.emptyLeftInv
    refine some ⟨k, ?_⟩
    intro ρ a z h
    have e := w.splitEmptyLeft ρ.2
    change (w.split ρ.2).2 = ρ.2 at e
    dsimp only [Cover.split] at h
    rw [e] at h
    exact @h
  | both w =>
    cases w.emptyLeftInv
    refine some ⟨k.before (.dup ⟨0, by decide⟩ (Nat.succ_pos _)) 3, ?_⟩
    intro ρ a z h
    have e := w.splitEmptyLeft ρ.2
    change (w.split ρ.2).2 = ρ.2 at e
    dsimp only [Cover.split] at h
    rw [e] at h
    intro _ _ _ p
    exact Block.Valid.before h (fun _ => Runs.dup (height ρ.2)) p
  | right w =>
    exact (pick w).map fun y => ⟨k.before y.code y.gas, by
      intro ρ a z h
      refine Block.Valid.before h ?_
      intro cd code pc stop st p
      have path := y.sound cd (All.map pack ρ) st p
      rw [mapCover _ ρ] at path
      exact path⟩

private def unitCut (ops : PureOp L V) (w : Cover [] Δ Θ) (k : Block (Δ.length+1)) :
    {x // Feeds ops .unit w k x} := by
  cases w.emptyLeftInv
  refine ⟨k.before .push0 2, ?_⟩
  intro ρ a z h
  have e := w.splitEmptyLeft ρ
  change (w.split ρ).2 = ρ at e
  rw [e] at h
  intro _ _ _ p
  exact Block.Valid.before h (fun _ => Runs.push0 (height ρ)) p

/-- Every descent and resumption returns control to the tail loop.
The continuation carries the proof for precisely the block it receives. -/
private abbrev Search (α : Type) := Bounce (Option α)

private def producer {α : Type} (compiler : Compiler (L := L) ops) :
    {A : Ty L.Base} → {Γ Δ Θ : Ctx L.Base} → (p : Producer L A Γ) → (w : Cover Γ Δ Θ) →
    (k : Block (Δ.length+1)) → ({x // Feeds ops p w k x} → Search α) → Search α
  | _, _, _, _, .var, w, k, done =>
    match variableCut ops w k with
    | some x => .more fun _ => done x
    | none => .done none
  | _, _, _, _, .unit, w, k, done => .more fun _ => done (unitCut ops w k)
  | A, _, Δ, _, .prim op p, w, k, done =>
    if singleSlot A then
      match compiler op Δ.length with
      | none => .done none
      | some u => .more fun _ =>
        producer compiler p w (k.before u.code u.gas) fun b => .more fun _ =>
          done ⟨b.val, fun ρ a z h => b.property ρ a z
            (Block.Valid.before h (fun cd => u.sound cd _ _ (height (w.split ρ).2)))⟩
    else .done none
  | .sum A B, _, _, _, .inl p, w, k, done =>
    if singleSlot (.sum A B) then .more fun _ =>
      producer compiler p w (k.before (.before .pop .push0) 4) fun b => .more fun _ =>
        done ⟨b.val, fun ρ a z h => b.property ρ a z (Block.Valid.before h
          (fun _ => Runs.then (Runs.pop (height (w.split ρ).2))
            (Runs.push0 (height (w.split ρ).2))))⟩
    else .done none
  | .sum A B, _, _, _, .inr p, w, k, done =>
    if singleSlot (.sum A B) then .more fun _ =>
      producer compiler p w (k.before (.before .pop (.push ⟨0, by decide⟩ 1)) 5) fun b => .more fun _ =>
        done ⟨b.val, fun ρ a z h => b.property ρ a z (Block.Valid.before h
          (fun _ => Runs.then (Runs.pop (height (w.split ρ).2))
            (Runs.push ⟨0, by decide⟩ 1 (height (w.split ρ).2))))⟩
    else .done none
  | _, _, _, _, .pair _ _ _, _, _, _ => .done none

/-! ## Transfers and handlers -/

/-- An outer exit always needs an explicit transfer or a return. -/
private def outer {S : Type u} (w : Fin 32) {A : Ty S} :
    {D : Ctx S} → (i : Elem A D) →
    {x : Lowered [A] D (fun ρ => ExitVal.inject i ρ.1) // x.block.falls = false}
  | [_], .here =>
    ⟨⟨⟨[], false, returnWord, 13⟩, fun _ _ {_ _ _} p _ _ cd st =>
      ⟨13, Nat.le_refl _, runReturn p cd st _⟩⟩, rfl⟩
  | _ :: _ :: _, .here =>
    ⟨⟨⟨[true], false, .jump w, 11⟩, fun ρ _ {_ _ _} p h _ cd st =>
      ⟨11, Nat.le_refl _, p.runJump (s := [pack A ρ.1]) rfl h.1 cd st⟩⟩, rfl⟩
  | [_], .there i => i.ofNil
  | _ :: _ :: _, .there i =>
    let sub := outer w i
    ⟨⟨⟨false :: sub.val.block.live, sub.val.block.falls, sub.val.block.body, sub.val.block.gas⟩,
      fun ρ a {_ _ _} p h _ => sub.val.sound ρ (fun n => a (n+1)) p h
        (fun e => False.elim (Bool.noConfusion (sub.property.symm.trans e)))⟩, sub.property⟩

set_option backward.match.sparseCases false in
/-- Only the head of the current join can be adjacent. -/
private def transfer {S : Type u} (w : Fin 32) {A : Ty S} :
    {D : Ctx S} → (i : Elem A D) → Bool →
    Lowered [A] D (fun ρ => ExitVal.inject i ρ.1)
  | _ :: _ :: _, .here, true =>
    ⟨⟨[false], true, .skip, 0⟩, by
      intro ρ a code pc stop p _ adj cd st
      have eq : (a 0).2 = pc := (adj rfl).trans (Placed.skip p).symm
      refine ⟨0, Nat.le_refl _, ?_⟩
      change Machine.Reaches _ _ _ _ ⟨(a 0).2, [pack A ρ.1], [], 0, st⟩
      rw [eq]
      exact .refl _⟩
  | _, i, _ => (outer w i).val

private def handle {S : Type u} {A B : Ty S} {Γ D : Ctx S}
    {d : Env V Γ → ExitVal V (A :: B :: D)}
    {f : Env V [A] → ExitVal V (B :: D)}
    (x : Lowered Γ (A :: B :: D) d) (k : Lowered [A] (B :: D) f) :
    Option (Lowered Γ (B :: D) (fun ρ => Sum.elim (fun v => f (v, ⟨⟩)) id (d ρ))) :=
  match x with
  | ⟨⟨true :: l, _, body, gas⟩, sound⟩ =>
    some ⟨Block.bind (l := l) body gas k.block, fun ρ a =>
      Block.bindValid (out := d ρ) (f := fun v => f (v, ⟨⟩)) (a := a) (B := B) (D := D)
        (fun b => @sound ρ (pushTarget b a)) (fun v => @k.sound (v, ⟨⟩) a)⟩
  | ⟨⟨false :: l, true, body, gas⟩, sound⟩ =>
    some ⟨Block.inlineAt (l := l) body gas k.block, fun ρ a =>
      Block.inlineValid (out := d ρ) (f := fun v => f (v, ⟨⟩)) (a := a) (B := B) (D := D)
        (fun b => @sound ρ (pushTarget b a)) (fun v => @k.sound (v, ⟨⟩) a)⟩
  | ⟨⟨[], _, _, _⟩, _⟩ | ⟨⟨false :: _, false, _, _⟩, _⟩ => none

private def joinCut {S : Type u} {A : Ty S} {Γ Δ Θ D : Ctx S}
    {d : Env V Γ → ExitVal V (A :: D)}
    {f : Env V (A :: Δ) → ExitVal V D}
    (w : Cover Γ Δ Θ) (x : Lowered Γ (A :: D) d) (k : Lowered (A :: Δ) D f) :
    Option (Lowered Θ D (fun ρ =>
      Sum.elim (fun v => f (v, (w.split ρ).2)) id (d (w.split ρ).1))) := by
  cases Δ with
  | cons => exact none
  | nil =>
    cases D with
    | nil => exact none
    | cons B D =>
      cases w.emptyRightInv
      exact (handle x k).map fun z => ⟨z.block, fun ρ a => by
        have h := w.splitEmptyRight ρ
        change (w.split ρ).1 = ρ at h
        rw [h]
        exact @z.sound ρ a⟩

/-- Defer materializing a discarded argument until the enclosing rule
knows whether it even occupies a stack slot. JUMPI consumes the tag, so
the two unit arms need no PUSH/POP when the payload is unused. -/
private inductive Demand {S : Type u} (A : Ty S) (Γ D : Ctx S)
    (f : Env V (A :: Γ) → ExitVal V D) where
  | use (c : Lowered (A :: Γ) D f)
  | discard (block : Block Γ.length)
      (sound : ∀ v ρ a, block.Valid (stack ρ) a (exit (D := D) a (f (v, ρ))))

private def Demand.receive {S : Type u} {A : Ty S} {Γ D : Ctx S}
    {f : Env V (A :: Γ) → ExitVal V D} :
    Demand A Γ D f → Lowered (A :: Γ) D f
  | .use c => c
  | .discard b h => ⟨b.before .pop 2, fun ρ a =>
      Block.Valid.before (h ρ.1 ρ.2 a) (fun _ => Runs.pop (height ρ.2))⟩

private def Demand.unitArm {S : Type u} {Γ D : Ctx S}
    {f : Env V (.one :: Γ) → ExitVal V D} :
    Demand .one Γ D f → Lowered Γ D (fun ρ => f (⟨⟩, ρ))
  | .use c => c.prepend .push0 2 (fun ρ => (⟨⟩, ρ)) (fun ρ _ => Runs.push0 (height ρ))
  | .discard b h => ⟨b, h ⟨⟩⟩

/-- After JUMPI consumes the tag, each arm removes exactly the slots used
only by its sibling. Shared slots keep their relative order on both paths. -/
private def Lowered.restrict {S : Type u} {Γ Θ D : Ctx S} {f : Env V Γ → ExitVal V D}
    (c : Lowered Γ D f) (t : Thin Γ Θ) :
    Option (Lowered Θ D (fun ρ => f (t.select ρ))) := do
  let q ← trim 0 t
  return c.prepend q.project q.gas t.select (fun ρ cd => by
    intro _ _ _ st placed
    have run := q.run cd (All.map pack ρ) st placed
    rw [mapThin] at run
    exact run)

private def choice {S : Type u} {A B : Ty S} {Γ Δ Θ D : Ctx S}
    {f : Env V (A :: Γ) → ExitVal V D} {g : Env V (B :: Δ) → ExitVal V D}
    (w : Fin 32) (l : Demand A Γ D f) (c : Cover Γ Δ Θ) (r : Demand B Δ D g) :
    Option (Demand (.sum A B) Θ D (fun ρ =>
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
        rintro ⟨v | v, ρ⟩ t
        · rw [← c.selectLeft ρ]
          exact Block.Valid.left (a.sound ρ t) (height ρ) w h
        · rw [← c.selectRight ρ]
          exact Block.Valid.right (b.sound ρ t) (height ρ) w h
    | _ => exact none
  | _ => exact none

private def resume {α β : Type} (k : β → Search α) : Option β → Search α
  | none => .done none
  | some x => .more fun _ => k x

mutual
  private def consumer {α : Type} (compiler : Compiler (L := L) ops) (width : Fin 32) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) → (hk : k.isPure) →
      Bool → (Demand A Γ D (fun ρ => k.runPure V ops hk ρ.2 ρ.1) → Search α) → Search α
    | _, _, _, .covar i, _, adj, done =>
      .more fun _ => done (.use (transfer width i adj))
    | _, _, _, .muTilde d, h, adj, done => .more fun _ =>
      command compiler width d h adj fun x => .more fun _ => done (.use x)
    | _, _, _, .drop d, h, adj, done => .more fun _ =>
      command compiler width d h adj fun x => .more fun _ =>
        done (.discard x.block (fun _ ρ a => @x.sound ρ a))
    | _, _, _, .caseSum l c r, h, adj, done => .more fun _ =>
      consumer compiler width l h.1 false fun a => .more fun _ =>
        consumer compiler width r h.2 adj fun b => resume done (choice width a c b)
    | _, _, _, .split _, _, _, _ => .done none

  private def command {α : Type} (compiler : Compiler (L := L) ops) (width : Fin 32) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (hd : d.isPure) →
      Bool → (Lowered Γ D (d.runPure V ops hd) → Search α) → Search α
    | _, _, .cut p w k, h, adj, done => .more fun _ =>
      consumer compiler width k h adj fun target =>
        let c := target.receive
        producer compiler p w c.block fun x => .more fun _ =>
          done ⟨x.val, fun ρ a => x.property ρ a _
            (c.sound (p.evalVal V ops (w.split ρ).1, (w.split ρ).2) a)⟩
    | _, _, .join d w k, h, adj, done => .more fun _ =>
      command compiler width d h.1 true fun x => .more fun _ =>
        consumer compiler width k h.2 adj fun y => resume done (joinCut w x y.receive)
    | _, _, .perform _ _ _ _, h, _, _ => False.elim h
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
  sound : ∀ {code}, assemble fragment = some code → ∀ cd st,
    ∃ g, g ≤ gas ∧ Machine.Ends cd code ⟨0, [], [], 0, st⟩ g (some ([answer cd], st))

private def close (b : Block 0) (answer : CallData → Nat)
    (sound : ∀ {code}, Placed b.body code 0 code.length (project b.live (fun _ => (0, 0))) →
      Hits code b.live (fun _ => (0, 0)) → b.falls = false → ∀ cd st,
      Finishes cd code ⟨0,[],[],0,st⟩ b.gas (none, answer cd)) :
    Option (Program answer) := by
  rcases b with ⟨mask, fall, body, gas⟩
  cases mask with
  | cons => exact none
  | nil =>
    cases fall with
    | true => exact none
    | false =>
      exact some ⟨body, gas, fun h cd st =>
        sound (assemble_placed h) True.intro rfl cd st⟩

/-- Lower a pure, single-word-returning command for a supplied input ABI.
Unsupported terms and unresolved exits have no compiled program. -/
def compileWith (compiler : Compiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L [.base a] Γ) (hd : d.isPure) :
    Option (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) := do
  guard (Γ.all singleSlot)
  let x ← (command compiler width d hd false (fun x => .done (some x))).run
  let b := x.block.before input.code input.gas
  close b _ (fun p hits adj cd st => by
    obtain ⟨_, start, body⟩ := Placed.before p
    exact Finishes.prepend (input.sound cd st start)
      (x.sound (input.read cd) (fun _ => (0, 0)) body hits (by change x.block.falls = false at adj; rw [adj]; intro; contradiction) cd st))

/-- End-to-end elimination rule for partial lowering and assembly. The
bound comes from the very program whose emission succeeded. -/
theorem compileWith_sound (compiler : Compiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L [.base a] Γ) (hd : d.isPure)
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
    change Machine.Reaches cd code _ 17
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
    (d : Command L [.base b] [.base a, .sum .one .one]) (hd : d.isPure) :=
  compileWith compiler width wordFlag d hd

end Sonatina.Typed.Lower
