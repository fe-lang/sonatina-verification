import Backend.Evm.Lower.Interface

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

/-! ## Live exits

A live exit records its exact stack height. An unused exit still
counts as an exit occurrence. Only two uses of the *same* occurrence
contract. The last, external return is inlined at every use. -/

/-- A live occurrence carries the emitted byte offset and its instruction
index. A fall-through edge needs only the index. -/
abbrev Targets := Nat → Nat × Nat

def ports : List (Option Nat) → List Nat
  | [] => []
  | some h :: m => h :: ports m
  | none :: m => ports m

def project : (m : List (Option Nat)) → Targets → Addresses (ports m)
  | [], _ => ⟨⟩
  | some _ :: m, t => ((t 0).1, project m (fun n => t (n+1)))
  | none :: m, t => project m (fun n => t (n+1))

def Hits (code : List Opcode) : List (Option Nat) → Targets → Prop
  | [], _ => True
  | some _ :: m, t => jumpTarget code (t 0).1 = some (t 0).2 ∧ Hits code m (fun n => t (n+1))
  | none :: m, t => Hits code m (fun n => t (n+1))

/-- Cover stores its three list indices. Retain the computed suffixes so
each constructor can share them instead of traversing the masks again. -/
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

structure Union (x y : List (Option Nat)) where
  live : List (Option Nat)
  wires : Wires (ports x) (ports y) (ports live)
  route : ∀ t, wires.get.split (project live t) = (project x t, project y t)
  hits : ∀ {code t}, Hits code live t → Hits code x t ∧ Hits code y t

def Union.cover {x y : List (Option Nat)} (u : Union x y) := u.wires.get

def shared {x y : List (Option Nat)} (h : Nat) (tail : Option (Union x y)) :
    Option (Union (some h :: x) (some h :: y)) := do
    let u ← tail
    return ⟨some h :: u.live, u.wires.both h, fun t => by
        dsimp only [ports]
        rw [Wires.get_both u.wires]
        exact congrArg (fun p : Addresses (ports x) × Addresses (ports y) =>
          (((t 0).1, p.1), (t 0).1, p.2)) (u.route (fun n => t (n+1))),
      fun h => ⟨⟨h.1, (u.hits h.2).1⟩, h.1, (u.hits h.2).2⟩⟩

def unite : (x y : List (Option Nat)) → Option (Union x y)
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

end Sonatina.Typed.Lower
