import Backend.Evm.Lower.Interface

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

/-! ## Physical jump imports

The sequent cover determines the destination of every transfer. Inlined
returns and fall-throughs need no labels. Only actual jumps contribute
imports, each carrying a stack height and the number of frames since
the preceding label (or since the head for the first import). Skipping a captured frame
increases one gap, without growing the list. -/

abbrev Targets := Nat → Nat × Nat

structure Import where
  gap : Nat
  height : Nat

abbrev Imports := List Import

def ports : Imports → List Nat
  | [] => []
  | i :: m => i.height :: ports m

def advance (d : Nat) (t : Targets) : Targets := fun j => t (j+d)

def project : (m : Imports) → Targets → Addresses (ports m)
  | [], _ => ⟨⟩
  | i :: m, t => ((t i.gap).1, project m (advance (i.gap+1) t))

def Hits (code : List Opcode) : Imports → Targets → Prop
  | [], _ => True
  | i :: m, t => jumpTarget code (t i.gap).1 = some (t i.gap).2 ∧ Hits code m (advance (i.gap+1) t)

/-- Cover stores its three list indices. Retain the computed suffixes so
each constructor can share them instead of traversing the ports again. -/
structure Wires (X Y Z : List Nat) where
  xs : List Nat
  ys : List Nat
  zs : List Nat
  witness : Cover xs ys zs
  hx : xs = X
  hy : ys = Y
  hz : zs = Z

namespace Wires

variable {X Y Z : List Nat}

def get (w : Wires X Y Z) : Cover X Y Z := by
  rcases w with ⟨_, _, _, c, rfl, rfl, rfl⟩
  exact c

def both (w : Wires X Y Z) (h : Nat) : Wires (h :: X) (h :: Y) (h :: Z) :=
  ⟨h :: w.xs, h :: w.ys, h :: w.zs, .both w.witness,
    congrArg (h :: ·) w.hx, congrArg (h :: ·) w.hy, congrArg (h :: ·) w.hz⟩

theorem get_both (w : Wires X Y Z) (h : Nat) :
    (w.both h).get = Cover.both w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

def left (w : Wires X Y Z) (h : Nat) : Wires (h :: X) Y (h :: Z) :=
  ⟨h :: w.xs, w.ys, h :: w.zs, .left w.witness,
    congrArg (h :: ·) w.hx, w.hy, congrArg (h :: ·) w.hz⟩

theorem get_left (w : Wires X Y Z) (h : Nat) :
    (w.left h).get = Cover.left w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

def right (w : Wires X Y Z) (h : Nat) : Wires X (h :: Y) (h :: Z) :=
  ⟨w.xs, h :: w.ys, h :: w.zs, .right w.witness,
    w.hx, congrArg (h :: ·) w.hy, congrArg (h :: ·) w.hz⟩

theorem get_right (w : Wires X Y Z) (h : Nat) :
    (w.right h).get = Cover.right w.get := by
  rcases w with ⟨_, _, _, _, rfl, rfl, rfl⟩
  rfl

end Wires

structure Union (x y : Imports) where
  live : Imports
  wires : Wires (ports x) (ports y) (ports live)
  route : ∀ t, wires.get.split (project live t) = (project x t, project y t)
  hits : ∀ {code t}, Hits code live t → Hits code x t ∧ Hits code y t

def Union.cover {x y : Imports} (u : Union x y) := u.wires.get

namespace Union

variable {x y : Imports} {a b i j : Nat}

private def both (u : Union x y) (i a : Nat) : Union (⟨i,a⟩ :: x) (⟨i,a⟩ :: y) :=
  ⟨⟨i,a⟩ :: u.live, u.wires.both a, fun t => by
    dsimp only [ports]
    rw [Wires.get_both]
    exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
      (((t i).1, p.1), (t i).1, p.2)) (u.route (advance (i+1) t)),
    fun h => ⟨⟨h.1, (u.hits h.2).1⟩, h.1, (u.hits h.2).2⟩⟩

private theorem project_gap (t : Targets) :
    project (⟨j,b⟩ :: y) (advance (i+1) t) = project (⟨j+(i+1),b⟩ :: y) t := by
  have aux (z : Imports) {f g : Targets} (h : ∀ n, f n = g n) :
      project z f = project z g := by
    induction z generalizing f g with
    | nil => rfl
    | cons k _ ih =>
      dsimp only [project]
      exact congr (congrArg Prod.mk (congrArg Prod.fst (h k.gap))) (ih (fun n => h (n+(k.gap+1))))
  exact congrArg (Prod.mk (t (j+(i+1))).1) (aux y fun n =>
    congrArg t (by rw [Nat.add_assoc, Nat.succ_add]))

private theorem hits_gap {t : Targets} {code : List Opcode}
    (h : Hits code (⟨j,b⟩ :: y) (advance (i+1) t)) :
    Hits code (⟨j+(i+1),b⟩ :: y) t := by
  have aux (z : Imports) {f g : Targets} (h : ∀ n, f n = g n) : Hits code z f → Hits code z g := by
    induction z generalizing f g with
    | nil => exact id
    | cons k _ ih =>
      intro hit
      exact ⟨h k.gap ▸ hit.1, ih (fun n => h (n+(k.gap+1))) hit.2⟩
  exact ⟨h.1, aux y (fun n => congrArg t (by rw [Nat.add_assoc, Nat.succ_add])) h.2⟩

private def left (a : Nat) (i : Nat) (u : Union x (⟨j,b⟩ :: y)) :
    Union (⟨i,a⟩ :: x) (⟨j+(i+1),b⟩ :: y) :=
  ⟨⟨i,a⟩ :: u.live, u.wires.left a, fun t => by
    dsimp only [ports]
    rw [Wires.get_left]
    exact (congrArg (fun p : Addresses (ports x) × Addresses (b :: ports y) =>
      (((t i).1, p.1), p.2)) (u.route (advance (i+1) t))).trans
      (congrArg (Prod.mk _) (project_gap t)),
    fun h => ⟨⟨h.1, (u.hits h.2).1⟩, hits_gap (u.hits h.2).2⟩⟩

private def right (a : Nat) (i : Nat) (u : Union (⟨j,b⟩ :: y) x) :
    Union (⟨j+(i+1),b⟩ :: y) (⟨i,a⟩ :: x) :=
  ⟨⟨i,a⟩ :: u.live, u.wires.right a, fun t => by
    dsimp only [ports]
    rw [Wires.get_right]
    exact (congrArg (fun p : Addresses (b :: ports y) × Addresses (ports x) =>
      (p.1, (t i).1, p.2)) (u.route (advance (i+1) t))).trans
      (congrArg (fun z => (z,_)) (project_gap t)),
    fun h => ⟨hits_gap (u.hits h.2).1, h.1, (u.hits h.2).2⟩⟩

end Union

private theorem gap_restore {n m : Nat} (h : n ≤ m) : m - n + n = m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero n h)
    | succ m =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private def mergeImports : Nat → (x y : Imports) → Option (Union x y)
  | _, [], y =>
    let p := ports y
    some ⟨y, ⟨[], p, p, Cover.allRight p, rfl, rfl, rfl⟩,
      fun _ => passSplit _, fun h => ⟨True.intro, h⟩⟩
  | _, b :: x, [] =>
    let p := ports (b :: x)
    some ⟨b :: x, ⟨p, [], p, (Cover.allRight p).flip, rfl, rfl, rfl⟩, fun t => by
        exact (Sep.splitFlip (F := fun _ => Nat) _ (project (b :: x) t)).trans
          (congrArg Prod.swap (passSplit _)), fun h => ⟨h, True.intro⟩⟩
  | 0, _ :: _, _ :: _ => none
  | n+1, ⟨i,a⟩ :: x, ⟨j,b⟩ :: y => by
    by_cases lt : i < j
    · have hr := gap_restore lt
      generalize j - (i+1) = r at hr
      subst j
      exact (mergeImports n x (⟨r,b⟩ :: y)).map (Union.left a i)
    by_cases gt : j < i
    · have hr := gap_restore gt
      generalize i - (j+1) = r at hr
      subst i
      exact (mergeImports n (⟨r,a⟩ :: x) y).map (Union.right b j)
    have same := Nat.le_antisymm (Nat.le_of_not_lt gt) (Nat.le_of_not_lt lt)
    subst j
    by_cases h : a = b
    · subst b
      exact (mergeImports n x y).map (fun u => u.both i a)
    exact none

/-- Each merge step consumes at least one actual import. -/
def unite (x y : Imports) : Option (Union x y) := mergeImports (x.length + y.length) x y

end Sonatina.Typed.Lower
