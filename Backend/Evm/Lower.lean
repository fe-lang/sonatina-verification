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
set_option backward.match.sparseCases false

universe u p e

namespace Sonatina.Typed.Lower

open Prelude Sonatina.Binding Sonatina.Sequent

abbrev V {B : Type u} (_ : B) := Nat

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

private abbrev Targets := Nat → Nat

private def ports : List Bool → List Nat
  | [] => []
  | true :: m => 1 :: ports m
  | false :: m => ports m

private def project : (m : List Bool) → Targets → Addresses (ports m)
  | [], _ => ⟨⟩
  | true :: m, t => (t 0, project m (fun n => t (n+1)))
  | false :: m, t => project m (fun n => t (n+1))

private structure Union (x y : List Bool) where
  live : List Bool
  cover : Cover (ports x) (ports y) (ports live)
  route : ∀ t, cover.split (project live t) = (project x t, project y t)

private def unite : (x y : List Bool) → Union x y
  | [], [] => ⟨[], .nil, fun _ => rfl⟩
  | [], b :: y => ⟨b :: y, Cover.allRight _, fun _ => passSplit _⟩
  | b :: x, [] => ⟨b :: x, (Cover.allRight _).flip, fun t => by
      exact (Cover.splitFlip (F := fun _ => Nat) _ (project (b :: x) t)).trans
        (congrArg Prod.swap (passSplit _))⟩
  | true :: x, true :: y =>
    let u := unite x y
    ⟨true :: u.live, .both u.cover, fun t => by
      exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) => ((t 0, p.1), t 0, p.2))
        (u.route (fun n => t (n+1)))⟩
  | true :: x, false :: y =>
    let u := unite x y
    ⟨true :: u.live, .left u.cover, fun t => by
      exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) => ((t 0, p.1), p.2))
        (u.route (fun n => t (n+1)))⟩
  | false :: x, true :: y =>
    let u := unite x y
    ⟨true :: u.live, .right u.cover, fun t => by
      exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) => (p.1, t 0, p.2))
        (u.route (fun n => t (n+1)))⟩
  | false :: x, false :: y =>
    let u := unite x y
    ⟨false :: u.live, u.cover, fun t => u.route (fun n => t (n+1))⟩

/-- An exit either returns a word or transfers it to a particular byte offset. -/
private abbrev Result := Option Nat × Nat

private def exit {S : Type u} : {D : Ctx S} → Targets → ExitVal V D → Result
  | [], _, z => nomatch z
  | [a], _, z => (none, pack a (ExitVal.get z))
  | a :: b :: d, t, z =>
    Sum.elim (fun v => (some (t 0), pack a v)) (exit (D := b :: d) (fun n => t (n+1))) z

private def pushTarget (a : Nat) (t : Targets) : Targets
  | 0 => a
  | n+1 => t n

private def Finishes (cd : CallData) (code : List Opcode) (m : Machine)
    (bound : Nat) (r : Result) : Prop :=
  match r.1 with
  | none => ∃ g, g ≤ bound ∧ Machine.Ends cd code m g (some ([r.2], m.storage))
  | some a => ∀ k, jumpTarget code a = some k →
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
  · intro k hit
    obtain ⟨a, le, run⟩ := done k hit
    exact ⟨g + a, Nat.add_le_add_left le _, path.trans run⟩

private theorem Finishes.weaken {a : Nat} {state : Machine}
    (done : Finishes cd code state b r) (le : b ≤ a) : Finishes cd code state a r := by
  unfold Finishes at *
  cases e : r.1 <;> rw [e] at done
  · obtain ⟨g, h, run⟩ := done
    exact ⟨g, Nat.le_trans h le, run⟩
  · intro k hit
    obtain ⟨g, h, run⟩ := done k hit
    exact ⟨g, Nat.le_trans h le, run⟩

private structure Block (n : Nat) where
  live : List Bool
  body : Fragment n none ⟨[], ports live⟩
  gas : Nat

private def Block.Valid (x : Block n) (s : List Nat) (t : Targets) (r : Result) : Prop :=
  ∀ {code pc stop}, Placed x.body code pc stop (project x.live t) →
    ∀ (cd : CallData) (st : Nat → Nat), Finishes cd code ⟨pc,s,[],0,st⟩ x.gas r

private def Block.before (p : Closed m n) (g : Nat) (x : Block n) : Block m :=
  ⟨x.live, p.before x.body, g + x.gas⟩

private theorem Block.Valid.before {x : Block n} {p : Closed m n} {a : Targets}
    (ok : x.Valid t a r) (run : ∀ cd, Runs p cd s t g) : (x.before p g).Valid s a r := by
  intro code pc stop atPc cd st
  obtain ⟨_, first, next⟩ := Placed.before atPc
  exact Finishes.prepend (run cd st first) (ok next cd st)

private def Block.branch (width : Fin 32) (l r : Block n) : Block (n+1) :=
  let u := unite l.live r.live
  let test : Fragment (n+1) none ⟨[], n :: ports l.live⟩ :=
    .seq (.jumpi width) (.parallel .nil (.left (Cover.allRight _))) l.body
  ⟨u.live, .block test (.link (.right (Split.allRight _).flip) u.cover) r.body,
    13 + Nat.max l.gas (1 + r.gas)⟩

private theorem Block.paths {l r : Block n} {w : Fin 32} {a : Targets}
    (p : Placed (branch w l r).body code pc stop (project (branch w l r).live a)) :
    ∃ mid dest b, jumpTarget code b = some dest ∧ nth? code dest = some .jumpdest ∧
      Placed (.jumpi (h := n) w) code pc mid (b, ⟨⟩) ∧
      Placed l.body code mid dest (project l.live a) ∧
      Placed r.body code (dest+1) stop (project r.live a) := by
  unfold branch at p
  obtain ⟨dest, b, hit, mark, pair, right⟩ := Placed.link p
  obtain ⟨mid, test, left⟩ := Placed.parallel pair
  refine ⟨mid, dest, b, hit, mark, ?_⟩
  have e := (unite l.live r.live).route a
  rw [e] at test left right
  dsimp only [Split.merge, Cover.split] at test left
  rw [passMerge, passSplit] at test left
  exact ⟨test, left, right⟩

private theorem Block.Valid.left {l r : Block n} {a : Targets} {z : Result}
    (ok : l.Valid s a z) (hs : s.length = n) (w : Fin 32) :
    (branch w l r).Valid (0 :: s) a z := by
  intro code pc stop p cd st
  obtain ⟨_, _, _, _, _, test, arm, _⟩ := paths p
  have le : l.gas ≤ Nat.max l.gas (1 + r.gas) := by
    change l.gas ≤ if l.gas ≤ 1 + r.gas then 1 + r.gas else l.gas
    split
    · assumption
    · exact Nat.le_refl _
  exact Finishes.prepend (test.runJumpiZero hs cd st) ((ok arm cd st).weaken le)

private theorem Block.Valid.right {l r : Block n} {a : Targets} {z : Result}
    (ok : r.Valid s a z) (hs : s.length = n) (w : Fin 32) :
    (branch w l r).Valid (1 :: s) a z := by
  intro code pc stop p cd st
  obtain ⟨_, _, _, hit, mark, test, _, arm⟩ := paths p
  have le : 1 + r.gas ≤ Nat.max l.gas (1 + r.gas) := by
    change 1 + r.gas ≤ if l.gas ≤ 1 + r.gas then 1 + r.gas else l.gas
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_not_le (by assumption)
  have path := test.runJumpiNonzero hs hit (x := 1) (by decide) cd st
  have step := runDest (s := s) mark (hs.symm ▸ arm.entry) cd st
  exact Finishes.prepend path ((Finishes.prepend step (ok arm cd st)).weaken le)

private def Block.bind {l : List Bool} (body : Fragment n none ⟨[], 1 :: ports l⟩)
    (g : Nat) (k : Block 1) : Block n :=
  let u := unite l k.live
  ⟨u.live, .block body (.link (.right (Split.allRight _).flip) u.cover) k.body,
    g + (1 + k.gas)⟩

private theorem Block.bindValid {l : List Bool} {body : Fragment n none ⟨[], 1 :: ports l⟩}
    {k : Block 1} {S : Type u} {A B : Ty S} {D : Ctx S} {out : ExitVal V (A :: B :: D)}
    {f : Val V A → ExitVal V (B :: D)} {a : Targets}
    (first : ∀ b, (Block.mk (true :: l) body g).Valid s (pushTarget b a)
      (exit (D := A :: B :: D) (pushTarget b a) out))
    (next : ∀ x, k.Valid [pack A x] a (exit (D := B :: D) a (f x))) :
    (bind (l := l) body g k).Valid s a (exit (D := B :: D) a (Sum.elim f id out)) := by
  intro code pc stop p cd st
  unfold bind at p
  obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.link p
  rw [(unite l k.live).route a] at left right
  dsimp only [Split.merge] at left
  rw [passMerge] at left
  have run := first b left cd st
  cases out with
  | inl x =>
    obtain ⟨gas, le, path⟩ := run mid hit
    have step := runDest (s := [pack A x]) mark (show 1 ≤ 1024 by decide) cd st
    have done := Finishes.prepend step (next x right cd st)
    exact (Finishes.prepend path done).weaken (Nat.add_le_add_right le _)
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

private theorem mapSplit {S : Type u} : {X Y Z : Ctx S} → (w : Split X Y Z) → (ρ : Env V Z) →
    w.partition (All.map pack ρ) =
      (All.map pack (w.partition ρ).1, All.map pack (w.partition ρ).2)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, ρ => by
    dsimp only [All.map, Split.partition]
    rw [mapSplit w ρ.2]
  | _, _, _, .right w, ρ => by
    dsimp only [All.map, Split.partition]
    rw [mapSplit w ρ.2]

variable {ops : PureOp L V}

/-- Lower a producer against an already emitted continuation. The semantic
argument occurs only in the proposition, so code generation does not build
a closure computing the source function at every primitive. -/
private def Feeds (ops : PureOp L V) (p : Producer L A Γ) (w : Split Γ Δ Θ)
    (k : Block (Δ.length+1)) (x : Block Θ.length) : Prop :=
  ∀ (ρ : Env V Θ) a z,
    k.Valid (pack A (p.evalVal V ops (w.partition ρ).1) :: stack (w.partition ρ).2) a z →
    x.Valid (stack ρ) a z

private def variableCut (ops : PureOp L V) (w : Split [A] Δ Θ) (k : Block (Δ.length+1)) :
    Option {x // Feeds ops .var w k x} := by
  cases w with
  | left w =>
    cases w.emptyLeftInv
    refine some ⟨k, ?_⟩
    intro ρ a z h
    have e := w.partitionEmptyLeft ρ.2
    change (w.partition ρ.2).2 = ρ.2 at e
    dsimp only [Split.partition] at h
    rw [e] at h
    exact @h
  | right w =>
    exact (pick w).map fun y => ⟨k.before y.code y.gas, by
      intro ρ a z h
      refine Block.Valid.before h ?_
      intro cd code pc stop st p
      have path := y.sound cd (All.map pack ρ) st p
      rw [mapSplit _ ρ] at path
      exact path⟩

private def unitCut (ops : PureOp L V) (w : Split [] Δ Θ) (k : Block (Δ.length+1)) :
    {x // Feeds ops .unit w k x} := by
  cases w.emptyLeftInv
  refine ⟨k.before .push0 2, ?_⟩
  intro ρ a z h
  have e := w.partitionEmptyLeft ρ
  change (w.partition ρ).2 = ρ at e
  rw [e] at h
  intro _ _ _ p
  exact Block.Valid.before h (fun _ => Runs.push0 (height ρ)) p

private def producer (compiler : Compiler (L := L) ops) :
    {A : Ty L.Base} → {Γ Δ Θ : Ctx L.Base} → (p : Producer L A Γ) → (w : Split Γ Δ Θ) →
    (k : Block (Δ.length+1)) → Option {x // Feeds ops p w k x}
  | _, _, _, _, .var, w, k => variableCut ops w k
  | _, _, _, _, .unit, w, k => some (unitCut ops w k)
  | A, _, Δ, _, .prim op p, w, k => do
    guard (singleSlot A)
    let u ← compiler op Δ.length
    let b ← producer compiler p w (k.before u.code u.gas)
    return ⟨b.val, fun ρ a z h => b.property ρ a z
      (Block.Valid.before h (fun cd => u.sound cd _ _ (height (w.partition ρ).2)))⟩
  | .sum A B, _, _, _, .inl p, w, k => do
    guard (singleSlot (.sum A B))
    let b ← producer compiler p w (k.before (.before .pop .push0) 4)
    return ⟨b.val, fun ρ a z h => b.property ρ a z (Block.Valid.before h
      (fun _ => Runs.then (Runs.pop (height (w.partition ρ).2)) (Runs.push0 (height (w.partition ρ).2))))⟩
  | .sum A B, _, _, _, .inr p, w, k => do
    guard (singleSlot (.sum A B))
    let b ← producer compiler p w (k.before (.before .pop (.push ⟨0, by decide⟩ 1)) 5)
    return ⟨b.val, fun ρ a z h => b.property ρ a z (Block.Valid.before h
      (fun _ => Runs.then (Runs.pop (height (w.partition ρ).2))
        (Runs.push ⟨0, by decide⟩ 1 (height (w.partition ρ).2))))⟩
  | _, _, _, _, .pair _ _ _, _, _ => none

/-! ## Transfers and handlers -/

private def transfer {S : Type u} (w : Fin 32) {A : Ty S} :
    {D : Ctx S} → (i : Elem A D) →
    Lowered [A] D (fun ρ => ExitVal.inject i ρ.1)
  | [_], .here =>
    ⟨⟨[], returnWord, 13⟩, fun _ _ {_ _ _} p cd st => ⟨13, Nat.le_refl _, runReturn p cd st _⟩⟩
  | _ :: _ :: _, .here =>
    ⟨⟨[true], .jump w, 11⟩, fun ρ _ {_ _ _} p cd st _ hit =>
      ⟨11, Nat.le_refl _, p.runJump (s := [pack A ρ.1]) rfl hit cd st⟩⟩
  | [_], .there i => i.ofNil
  | _ :: _ :: _, .there i =>
    let sub := transfer w i
    ⟨⟨false :: sub.block.live, sub.block.body, sub.block.gas⟩,
      fun ρ a {_ _ _} p cd st => sub.sound ρ (fun n => a (n+1)) p cd st⟩

private def handle {S : Type u} {A B : Ty S} {Γ D : Ctx S}
    {d : Env V Γ → ExitVal V (A :: B :: D)}
    {f : Env V [A] → ExitVal V (B :: D)}
    (x : Lowered Γ (A :: B :: D) d) (k : Lowered [A] (B :: D) f) :
    Option (Lowered Γ (B :: D) (fun ρ => Sum.elim (fun v => f (v, ⟨⟩)) id (d ρ))) :=
  match x with
  | ⟨⟨true :: l, body, gas⟩, sound⟩ =>
    some ⟨Block.bind (l := l) body gas k.block, fun ρ a =>
      Block.bindValid (out := d ρ) (f := fun v => f (v, ⟨⟩)) (a := a) (B := B) (D := D)
        (fun b => @sound ρ (pushTarget b a)) (fun v => @k.sound (v, ⟨⟩) a)⟩
  | ⟨⟨[], _, _⟩, _⟩ | ⟨⟨false :: _, _, _⟩, _⟩ => none

private def joinCut {S : Type u} {A : Ty S} {Γ Δ Θ D : Ctx S}
    {d : Env V Γ → ExitVal V (A :: D)}
    {f : Env V (A :: Δ) → ExitVal V D}
    (w : Split Γ Δ Θ) (x : Lowered Γ (A :: D) d) (k : Lowered (A :: Δ) D f) :
    Option (Lowered Θ D (fun ρ =>
      Sum.elim (fun v => f (v, (w.partition ρ).2)) id (d (w.partition ρ).1))) := by
  cases Δ with
  | cons => exact none
  | nil =>
    cases D with
    | nil => exact none
    | cons B D =>
      cases w.emptyRightInv
      exact (handle x k).map fun z => ⟨z.block, fun ρ a => by
        have h := w.partitionEmptyRight ρ
        change (w.partition ρ).1 = ρ at h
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

private def choice {S : Type u} {A B : Ty S} {Γ D : Ctx S}
    {f : Env V (A :: Γ) → ExitVal V D} {g : Env V (B :: Γ) → ExitVal V D}
    (w : Fin 32) (l : Demand A Γ D f) (r : Demand B Γ D g) :
    Option (Demand (.sum A B) Γ D (fun ρ =>
      Sum.elim (fun v => f (v, ρ.2)) (fun v => g (v, ρ.2)) ρ.1)) := by
  cases A with
  | one =>
    cases B with
    | one =>
      refine some (.use ⟨Block.branch w l.unitArm.block r.unitArm.block, ?_⟩)
      rintro ⟨v | v, ρ⟩ a
      · exact Block.Valid.left (l.unitArm.sound ρ a) (height ρ) w
      · exact Block.Valid.right (r.unitArm.sound ρ a) (height ρ) w
    | _ => exact none
  | _ => exact none

mutual
  private def consumer (compiler : Compiler (L := L) ops) (width : Fin 32) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) → (hk : k.isPure) →
      Option (Demand A Γ D (fun ρ => k.runPure V ops hk ρ.2 ρ.1))
    | _, _, _, .covar i, _ => some (.use (transfer width i))
    | _, _, _, .muTilde d, h => (command compiler width d h).map Demand.use
    | A, _, Γ, .drop d, h => do
      let x ← command compiler width d h
      return .discard x.block (fun _ ρ a => @x.sound ρ a)
    | A, _, Γ, .dup d, h => do
      let x ← command compiler width d h
      return .use (x.prepend (Γ := A :: Γ) (.dup ⟨0, by decide⟩ (Nat.succ_pos _)) 3
        (fun ρ => (ρ.1, ρ)) (fun ρ _ => Runs.dup (height ρ.2)))
    | _, _, _, .caseSum l r, h => do
      let a ← consumer compiler width l h.1
      let b ← consumer compiler width r h.2
      choice width a b
    | _, _, _, .split _, _ => none

  private def command (compiler : Compiler (L := L) ops) (width : Fin 32) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (hd : d.isPure) →
      Option (Lowered Γ D (d.runPure V ops hd))
    | _, _, .cut p w k, h => do
      let target ← consumer compiler width k h
      let c := target.receive
      let x ← producer compiler p w c.block
      return ⟨x.val, fun ρ a => x.property ρ a _
        (c.sound (p.evalVal V ops (w.partition ρ).1, (w.partition ρ).2) a)⟩
    | _, _, .join d w k, h => do
      let x ← command compiler width d h.1
      let y ← consumer compiler width k h.2
      joinCut w x y.receive
    | _, _, .perform _ _ _ _, h => False.elim h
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

private def close {I : List Nat} (f : Fragment 0 none ⟨[], I⟩) (g : Nat)
    (i : Addresses I) (answer : CallData → Nat)
    (sound : ∀ {code}, Placed f code 0 code.length i → ∀ cd st,
      Finishes cd code ⟨0,[],[],0,st⟩ g (none, answer cd)) :
    Option (Program answer) := by
  cases I with
  | cons => exact none
  | nil => exact some ⟨f, g, fun h cd st => sound (assemble_placed h) cd st⟩

/-- Lower a pure, single-word-returning command for a supplied input ABI.
Unsupported terms and unresolved exits have no compiled program. -/
def compileWith (compiler : Compiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L [.base a] Γ) (hd : d.isPure) :
    Option (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) := do
  guard (Γ.all singleSlot)
  let x ← command compiler width d hd
  let b := x.block.before input.code input.gas
  close b.body b.gas (project b.live (fun _ => 0)) _ (fun p cd st => by
    obtain ⟨_, start, body⟩ := Placed.before p
    exact Finishes.prepend (input.sound cd st start)
      (x.sound (input.read cd) (fun _ => 0) body cd st))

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
      ⟨stop,[wrap256 (cd.word 0), if (if wrap256 (cd.word 32) = 0 then 1 else 0) = 0
        then 1 else 0],[],0,st⟩ at run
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
