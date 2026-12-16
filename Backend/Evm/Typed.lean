import Backend.Evm.EvmMachine
import Sonatina.Binding.Label

/-!
# Co-contextual EVM fragments

A label type is the number of words expected on entry. Instructions carry
their local stack effects. A terminating instruction has no fall-through
edge. Only a labeled entry can follow it. The choice of binding witness
determines the destination even when several labels have the same type.

Layout visits the fragment once. Synthesized sizes locate the next block,
exports record absolute byte positions, and a delayed emitter receives the
addresses of imports from the enclosing binding. Emission prepends to a
tail so grouping sequences does not copy previously emitted instructions.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed

open Prelude Sonatina.Binding

/-- Entry height, possible fall-through height and open label occurrences.
The index of PUSH, DUP and SWAP is zero-based, as in `Opcode`. -/
inductive Fragment : Nat → Option Nat → LabelIntf Nat → Type where
  | push0 {h} : Fragment h (some (h + 1)) ⟨[], []⟩
  | push {h} (w : Fin 32) (v : Nat) : Fragment h (some (h + 1)) ⟨[], []⟩
  | add {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | mul {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | sub {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | lt {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | eq {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | iszero {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩
  | calldataload {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩
  | pop {h} : Fragment (h + 1) (some h) ⟨[], []⟩
  | dup {h} (n : Fin 16) (accessible : n.val < h) : Fragment h (some (h + 1)) ⟨[], []⟩
  | swap {h} (n : Fin 16) (accessible : n.val + 1 < h) : Fragment h (some h) ⟨[], []⟩
  | mload {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩
  | mstore {h} : Fragment (h + 2) (some h) ⟨[], []⟩
  | ret {h} : Fragment (h + 2) none ⟨[], []⟩
  | revert {h} : Fragment (h + 2) none ⟨[], []⟩
  | stop {h} : Fragment h none ⟨[], []⟩
  | jumpdest {h} : Fragment h (some h) ⟨[h], []⟩
  | jump {h} (w : Fin 32) : Fragment h none ⟨[], [h]⟩
  | jumpi {h} (w : Fin 32) : Fragment (h + 1) (some h) ⟨[], [h]⟩
  | seq {pre h post X Y K} : Fragment pre (some h) X → Comp X Y K →
      Fragment h post Y → Fragment pre post K
  /-- Insert a JUMPDEST exporting the next block's entry height. -/
  | block {pre h post X Y K} : Fragment pre none X →
      Comp X ⟨h :: Y.exp, Y.imp⟩ K → Fragment h post Y → Fragment pre post K

variable {pre h : Nat} {post : Option Nat} {X Y K : LabelIntf Nat}

/-- Fall through to a fragment with no open labels. -/
def Fragment.next (x : Fragment pre (some h) K) (y : Fragment h post ⟨[], []⟩) :
    Fragment pre post K := .seq x .emptyRight y

/-- Prefix a fragment with code that has no open labels. -/
def Fragment.before (x : Fragment pre (some h) ⟨[], []⟩) (y : Fragment h post K) :
    Fragment pre post K := .seq x .emptyLeft y

private abbrev Addresses := All (fun _ : Nat => Nat)

private structure Plan (K : LabelIntf Nat) where
  size : Nat
  peak : Nat
  exports : Addresses K.exp
  emit : Addresses K.imp → List Opcode → Option (List Opcode)

private def plain (peak : Nat) (o : Opcode) : Plan ⟨[], []⟩ :=
  ⟨o.size, peak, ⟨⟩, fun _ tail => some (o :: tail)⟩

private def dest (h pc : Nat) : Plan ⟨[h], []⟩ :=
  ⟨1, h, (pc, ⟨⟩), fun _ tail => some (.jumpdest :: tail)⟩

private def branch (h peak : Nat) (w : Fin 32) (o : Opcode) : Plan ⟨[], [h]⟩ :=
  ⟨(w.val + 1) + 1 + 1, peak, ⟨⟩, fun i tail =>
    if i.1 < 256 ^ (w.val + 1) then some (.push w i.1 :: o :: tail) else none⟩

private def combine (x : Plan X) (w : Comp X Y K) (y : Plan Y) : Plan K :=
  let addresses := w.route x.exports y.exports
  ⟨x.size + y.size, Nat.max x.peak y.peak, addresses.1,
    fun i tail =>
      let (l, r) := addresses.2 i
      (y.emit r tail).bind (x.emit l)⟩

private def layout : {pre : Nat} → {post : Option Nat} → {K : LabelIntf Nat} →
    Fragment pre post K → Nat → Plan K
  | h, _, _, .push0, _ => plain (h + 1) .push0
  | h, _, _, .push w v, _ => plain (h + 1) (.push w v)
  | _, _, _, .add (h := h), _ => plain (h + 2) .add
  | _, _, _, .mul (h := h), _ => plain (h + 2) .mul
  | _, _, _, .sub (h := h), _ => plain (h + 2) .sub
  | _, _, _, .lt (h := h), _ => plain (h + 2) .lt
  | _, _, _, .eq (h := h), _ => plain (h + 2) .eq
  | _, _, _, .iszero (h := h), _ => plain (h + 1) .iszero
  | _, _, _, .calldataload (h := h), _ => plain (h + 1) .calldataload
  | _, _, _, .pop (h := h), _ => plain (h + 1) .pop
  | h, _, _, .dup n _, _ => plain (h + 1) (.dup n)
  | h, _, _, .swap n _, _ => plain h (.swap n)
  | _, _, _, .mload (h := h), _ => plain (h + 1) .mload
  | _, _, _, .mstore (h := h), _ => plain (h + 2) .mstore
  | _, _, _, .ret (h := h), _ => plain (h + 2) .ret
  | _, _, _, .revert (h := h), _ => plain (h + 2) .revert
  | h, _, _, .stop, _ => plain h .stop
  | h, _, _, .jumpdest, pc => dest h pc
  | h, _, _, .jump w, _ => branch h (h + 1) w .jump
  | h + 1, _, _, .jumpi w, _ => branch h (h + 2) w .jumpi
  | _, _, _, .seq x w y, pc =>
    let l := layout x pc
    combine l w (layout y (pc + l.size))
  | _, _, _, .block (h := h) x w y, pc =>
    let l := layout x pc
    let entry := pc + l.size
    combine l w (combine (dest h entry) .label (layout y (entry + 1)))

/-- Fixed before supplying any import addresses, including every jump immediate. -/
def Fragment.byteSize (f : Fragment pre post K) : Nat := (layout f 0).size

/-- A structural peak over all blocks including the temporary destination
word pushed by each jump. The entry height is part of the peak. -/
def Fragment.maxStack (f : Fragment pre post K) : Nat := (layout f 0).peak

/-- Placement shifts addresses but leaves the resource estimates unchanged. -/
private theorem relocate (f : Fragment pre post K) (a b : Nat) :
    (layout f a).size = (layout f b).size ∧ (layout f a).peak = (layout f b).peak := by
  induction f generalizing a b with
  | seq x _ y ix iy =>
    have l := ix a b
    have r := iy (a + (layout x a).size) (b + (layout x b).size)
    dsimp only [layout, combine]
    rw [r.1, r.2, l.1, l.2]
    exact ⟨rfl, rfl⟩
  | block x _ y ix iy =>
    have l := ix a b
    have r := iy (a + (layout x a).size + 1) (b + (layout x b).size + 1)
    dsimp only [layout, combine, dest]
    rw [r.1, r.2, l.1, l.2]
    exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

private theorem leMax (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl _

theorem Fragment.entry_le_maxStack (f : Fragment pre post K) : pre ≤ f.maxStack := by
  induction f with
  | seq _ _ _ ih _ | block _ _ _ ih _ => exact Nat.le_trans ih (leMax _ _)
  | push0 | push | dup | jump | jumpi => exact Nat.le_succ _
  | _ => exact Nat.le_refl _

theorem Fragment.seq_cost (x : Fragment pre (some h) X) (w : Comp X Y K)
    (y : Fragment h post Y) :
    (x.seq w y).byteSize = x.byteSize + y.byteSize ∧
    (x.seq w y).maxStack = Nat.max x.maxStack y.maxStack :=
  let r := relocate y (0 + x.byteSize) 0
  ⟨congrArg (x.byteSize + ·) r.1, congrArg (Nat.max x.maxStack) r.2⟩

theorem Fragment.block_cost (x : Fragment pre none X) (w : Comp X ⟨h :: Y.exp, Y.imp⟩ K)
    (y : Fragment h post Y) :
    (x.block w y).byteSize = x.byteSize + (1 + y.byteSize) ∧
    (x.block w y).maxStack = Nat.max x.maxStack y.maxStack :=
  let r := relocate y (0 + x.byteSize + 1) 0
  ⟨congrArg (fun n => x.byteSize + (1 + n)) r.1,
   congrArg (Nat.max x.maxStack)
     ((congrArg (Nat.max h) r.2).trans (Nat.max_eq_right y.entry_le_maxStack))⟩

/-- Close the two directions of address flow. Reject a stack peak above 1024
or an unrepresentable destination. Ordinary data PUSHes use Opcode truncation. -/
def assemble (f : Fragment pre post ⟨[], []⟩) : Option (List Opcode) :=
  let plan := layout f 0
  if plan.peak ≤ 1024 then plan.emit ⟨⟩ [] else none

private theorem peakAssoc (x y z : Nat) :
    Nat.max (Nat.max x y) z = Nat.max x (Nat.max y z) := by
  have left {a b : Nat} (h : b ≤ a) : Nat.max a b = a := by
    change (if a ≤ b then b else a) = a
    split
    · exact Nat.le_antisymm h (by assumption)
    · rfl
  have right {a b : Nat} (h : a ≤ b) : Nat.max a b = b := Nat.max_eq_right h
  cases Nat.le_total x y with
  | inl h => rw [right h, right (Nat.le_trans h (leMax y z))]
  | inr h =>
    rw [left h]
    cases Nat.le_total y z with
    | inl yz => rw [right yz]
    | inr zy => rw [left zy, left h, left (Nat.le_trans zy h)]

variable {Z U : LabelIntf Nat} {k : Nat}

/-- Reassociate three consecutive fragments, preserving the routing of all
three sets of references, including repeated heights. -/
def Fragment.seqAssoc (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z K) (z : Fragment k post Z) :
    Fragment pre post K :=
  let p := w.assoc t
  .seq x p.2.1 (.seq y p.2.2 z)

private def Plan.Agrees (l r : Plan K) : Prop :=
  l.size = r.size ∧ l.peak = r.peak ∧ l.exports = r.exports ∧
    ∀ i tail, l.emit i tail = r.emit i tail

private theorem combineAssoc (x : Plan X) (w : Comp X Y U) (y : Plan Y)
    (t : Comp U Z K) (z : Plan Z) :
    let p := w.assoc t
    (combine (combine x w y) t z).Agrees (combine x p.2.1 (combine y p.2.2 z)) := by
  refine ⟨Nat.add_assoc _ _ _, peakAssoc _ _ _, w.exportsAssoc t _ _ _, ?_⟩
  intro i tail
  let emit (args : Addresses X.imp × Addresses Y.imp × Addresses Z.imp) :=
    (z.emit args.2.2 tail).bind fun ys => (y.emit args.2.1 ys).bind (x.emit args.1)
  have routes := w.importsAssoc t x.exports y.exports z.exports i
  exact (congrArg emit routes).trans (Option.bind_assoc _ _ _).symm

private theorem layoutAssoc (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z K) (z : Fragment k post Z) (pc : Nat) :
    (layout ((x.seq w y).seq t z) pc).Agrees (layout (x.seqAssoc w y t z) pc) := by
  let a := layout x pc
  let b := layout y (pc + a.size)
  let p := w.assoc t
  change (combine (combine a w b) t (layout z (pc + (a.size + b.size)))).Agrees
    (combine a p.2.1 (combine b p.2.2 (layout z (pc + a.size + b.size))))
  rw [Nat.add_assoc]
  exact combineAssoc _ _ _ _ _

theorem Fragment.seqAssoc_cost (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z K) (z : Fragment k post Z) :
    ((x.seq w y).seq t z).byteSize = (x.seqAssoc w y t z).byteSize ∧
    ((x.seq w y).seq t z).maxStack = (x.seqAssoc w y t z).maxStack :=
  let h := layoutAssoc x w y t z 0
  ⟨h.1, h.2.1⟩

/-- The result, including immediate-width and stack-height rejection, is
independent of how the consecutive pieces are grouped. -/
theorem assemble_seqAssoc (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z ⟨[], []⟩) (z : Fragment k post Z) :
    assemble ((x.seq w y).seq t z) = assemble (x.seqAssoc w y t z) := by
  have p := layoutAssoc x w y t z 0
  dsimp only [assemble]
  rw [p.2.1, p.2.2.2]

/-- Byte address of a genuine instruction boundary, relative to the block's base. -/
private def Marks (pc : Nat) (code : List Opcode) (a : Nat) : Prop :=
  ∃ k, nth? code k = some .jumpdest ∧ pc + offset code k = a

/-- Every jump has its own preceding immediate, wide enough for a permitted address. -/
private def Jumps (P : Nat → Prop) (code : List Opcode) : Prop :=
  ∀ j, nth? code j = some .jump ∨ nth? code j = some .jumpi →
    ∃ i w a, j = i + 1 ∧ nth? code i = some (.push w a) ∧ a < 256 ^ (w.val + 1) ∧ P a

private theorem appendAssoc (xs ys zs : List Opcode) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem appendNil (xs : List Opcode) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem sizeAppend (xs ys : List Opcode) :
    codeSize (xs ++ ys) = codeSize xs + codeSize ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, codeSize, ih, codeSize, Nat.add_assoc]

private theorem earlier (xs ys : List Opcode) (j : Nat) (h : j < xs.length) :
    nth? (xs ++ ys) j = nth? xs j ∧ offset (xs ++ ys) j = offset xs j := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have p := ih j (Nat.lt_of_succ_lt_succ h)
      exact ⟨p.1, congrArg (x.size + ·) p.2⟩

private theorem later (xs ys : List Opcode) (j : Nat) :
    nth? (xs ++ ys) (xs.length + j) = nth? ys j ∧
    offset (xs ++ ys) (xs.length + j) = codeSize xs + offset ys j := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.zero_add, codeSize, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_add, codeSize, Nat.add_assoc]
    exact ⟨ih.1, congrArg (x.size + ·) ih.2⟩

private theorem inBounds {xs : List Opcode} {j : Nat} {o : Opcode}
    (h : nth? xs j = some o) : j < xs.length := by
  induction xs generalizing j with
  | nil => cases h
  | cons x xs ih =>
    cases j with
    | zero => exact Nat.succ_pos _
    | succ j => exact Nat.succ_lt_succ (ih h)

private theorem Marks.left {pc a : Nat} {xs ys : List Opcode}
    (h : Marks pc xs a) : Marks pc (xs ++ ys) a := by
  obtain ⟨j, hj, ha⟩ := h
  have p := earlier xs ys j (inBounds hj)
  exact ⟨j, p.1.trans hj, (congrArg (pc + ·) p.2).trans ha⟩

private theorem Marks.right {pc a : Nat} {xs ys : List Opcode}
    (h : Marks (pc + codeSize xs) ys a) : Marks pc (xs ++ ys) a := by
  obtain ⟨j, hj, ha⟩ := h
  have p := later xs ys j
  refine ⟨xs.length + j, p.1.trans hj, ?_⟩
  rw [p.2, ← Nat.add_assoc, ha]

private theorem Jumps.append {P : Nat → Prop} {xs ys : List Opcode}
    (h : Jumps P xs) (g : Jumps P ys) : Jumps P (xs ++ ys) := by
  intro j hj
  cases Nat.lt_or_ge j xs.length with
  | inl lt =>
    rw [(earlier xs ys j lt).1] at hj
    obtain ⟨i, w, a, hi, push, ok⟩ := h j hj
    exact ⟨i, w, a, hi, (earlier xs ys i (inBounds push)).1.trans push, ok⟩
  | inr le =>
    obtain ⟨k, rfl⟩ := Nat.le.dest le
    rw [(later xs ys k).1] at hj
    obtain ⟨i, w, a, rfl, push, ok⟩ := g k hj
    exact ⟨xs.length + i, w, a, rfl, (later xs ys i).1.trans push, ok⟩

private theorem resolve {code : List Opcode} {a : Nat} (h : Marks 0 code a) :
    ∃ k, jumpTarget code a = some k ∧ offset code k = a ∧ nth? code k = some .jumpdest := by
  obtain ⟨k, hk, ha⟩ := h
  have hit : jumpTarget code a = some k := by
    rw [← ha, Nat.zero_add, jumpTarget, indexAt_offset code k .jumpdest hk]
    exact if_pos hk
  exact ⟨k, hit, jumpTarget_spec hit⟩

private abbrev Good (P : Nat → Prop) (_ : Nat) (a : Nat) : Prop := P a

/-- Exports must designate local instructions. A jump may instead use an
import. Quantifying over the ambient set of valid targets lets each child
use the other's exports in the very same composition, even in a cycle. -/
private def Valid (pc : Nat) (p : Plan K) : Prop :=
  ∀ i tail out, p.emit i tail = some out →
    ∃ code, out = code ++ tail ∧ codeSize code = p.size ∧
      AllHolds (Good (Marks pc code)) p.exports ∧
      ∀ P : Nat → Prop, (∀ a, Marks pc code a → P a) →
        AllHolds (Good P) i → Jumps P code

private theorem noJump (P : Nat → Prop) (o : Opcode)
    (hn : o ≠ .jump) (hi : o ≠ .jumpi) : Jumps P [o] := by
  intro j hj
  cases j with
  | zero =>
    cases hj with
    | inl e => exact False.elim (hn (Option.some.inj e))
    | inr e => exact False.elim (hi (Option.some.inj e))
  | succ j => cases hj <;> contradiction

private theorem plain_valid (pc peak : Nat) (o : Opcode)
    (hn : o ≠ .jump) (hi : o ≠ .jumpi) : Valid pc (plain peak o) := by
  intro i tail out h
  exact ⟨[o], (Option.some.inj h).symm, rfl, True.intro, fun P _ _ => noJump P o hn hi⟩

private theorem dest_valid (h pc : Nat) : Valid pc (dest h pc) := by
  intro i tail out e
  exact ⟨[.jumpdest], (Option.some.inj e).symm, rfl, ⟨⟨0, rfl, rfl⟩, True.intro⟩,
    fun P _ _ => noJump P .jumpdest (fun h => nomatch h) (fun h => nomatch h)⟩

private theorem branch_valid (pc h peak : Nat) (w : Fin 32) (o : Opcode)
    (sz : o.size = 1) : Valid pc (branch h peak w o) := by
  intro i tail out e
  change (if i.1 < 256 ^ (w.val + 1) then some (.push w i.1 :: o :: tail) else none) =
    some out at e
  split at e
  · rename_i fits
    refine ⟨[.push w i.1, o], (Option.some.inj e).symm, ?_, True.intro, ?_⟩
    · rw [codeSize, codeSize, sz]
      rfl
    intro P _ valid j hj
    cases j with
    | zero => cases hj with
      | inl e => cases e
      | inr e => cases e
    | succ j =>
      cases j with
      | zero => exact ⟨0, w, i.1, rfl, rfl, fits, valid.1⟩
      | succ j => cases hj <;> contradiction
  · cases e

private theorem combine_valid {pc : Nat} {x : Plan X} {y : Plan Y} (w : Comp X Y K)
    (hx : Valid pc x) (hy : Valid (pc + x.size) y) : Valid pc (combine x w y) := by
  intro i tail out emitted
  let args := w.imports x.exports y.exports i
  change (y.emit args.2 tail).bind (x.emit args.1) = some out at emitted
  cases he : y.emit args.2 tail with
  | none => rw [he] at emitted; cases emitted
  | some middle =>
    rw [he] at emitted
    obtain ⟨xs, ex, sx, bx, jx⟩ := hx args.1 middle out emitted
    obtain ⟨ys, ey, sy, bys, jy⟩ := hy args.2 tail middle he
    have left := AllHolds.imp (Good (Marks pc xs)) (Good (Marks pc (xs ++ ys)))
      (fun _ _ m => Marks.left m) bx
    have right := AllHolds.imp (Good (Marks (pc + x.size) ys)) (Good (Marks pc (xs ++ ys)))
      (fun _ _ m => Marks.right (by rw [sx]; exact m)) bys
    refine ⟨xs ++ ys, ?_, ?_, w.exports_ok _ _ _ left right, ?_⟩
    · rw [appendAssoc, ← ey, ex]
    · rw [sizeAppend, sx, sy]; rfl
    intro P mark hi
    have routed := w.imports_ok (Good P) x.exports y.exports i
      (AllHolds.imp _ _ (fun _ => mark) left) (AllHolds.imp _ _ (fun _ => mark) right) hi
    exact Jumps.append (jx P (fun _ m => mark _ (Marks.left m)) routed.1)
      (jy P (fun _ m => mark _ (Marks.right (by rw [sx]; exact m))) routed.2)

private theorem layout_valid (f : Fragment pre post K) (pc : Nat) : Valid pc (layout f pc) := by
  induction f generalizing pc with
  | jumpdest => exact dest_valid _ _
  | jump | jumpi => exact branch_valid _ _ _ _ _ rfl
  | seq _ w _ ih₁ ih₂ => exact combine_valid w (ih₁ pc) (ih₂ _)
  | block _ w _ ih₁ ih₂ =>
    exact combine_valid w (ih₁ pc) (combine_valid .label (dest_valid _ _) (ih₂ _))
  | _ => exact plain_valid _ _ _ (fun e => nomatch e) (fun e => nomatch e)

variable {f : Fragment pre post ⟨[], []⟩} {code : List Opcode}

private theorem closed (h : assemble f = some code) :
    f.maxStack ≤ 1024 ∧ codeSize code = f.byteSize ∧ Jumps (Marks 0 code) code := by
  change (if (layout f 0).peak ≤ 1024 then (layout f 0).emit ⟨⟩ [] else none) =
    some code at h
  split at h
  · rename_i peak
    obtain ⟨xs, e, size, _, jumps⟩ := layout_valid f 0 ⟨⟩ [] code h
    rw [appendNil] at e
    subst code
    exact ⟨peak, size, jumps _ (fun _ m => m) True.intro⟩
  · cases h

/-- Success requires the static peak to fit, including destination pushes. -/
theorem assemble_maxStack (h : assemble f = some code) : f.maxStack ≤ 1024 :=
  (closed h).1

/-- Successful resolution preserves the predicted number of bytes. -/
theorem assemble_codeSize (h : assemble f = some code) : codeSize code = f.byteSize :=
  (closed h).2.1

theorem assemble_length (h : assemble f = some code) : (encode code).length = f.byteSize :=
  (length_encode code).trans (assemble_codeSize h)

/-- Every emitted JUMP or JUMPI is immediately preceded by a PUSH of an
in-range byte address that the machine resolves to an actual JUMPDEST. -/
theorem assemble_jumpTargets (h : assemble f = some code) (j : Nat)
    (hj : nth? code j = some .jump ∨ nth? code j = some .jumpi) :
    ∃ i w a k, j = i + 1 ∧ nth? code i = some (.push w a) ∧ a < 256 ^ (w.val + 1) ∧
      jumpTarget code a = some k ∧ offset code k = a ∧ nth? code k = some .jumpdest := by
  obtain ⟨i, w, a, hi, push, fits, mark⟩ := (closed h).2.2 j hj
  obtain ⟨k, ok⟩ := resolve mark
  exact ⟨i, w, a, k, hi, push, fits, ok⟩

private def pushed (m : Machine) (a : Nat) : Machine :=
  {m with pc := m.pc + 1, stack := a :: m.stack}

private theorem pushTarget (h : assemble f = some code) (cd : CallData) (m : Machine)
    (room : m.stack.length < 1024)
    (j : nth? code (m.pc + 1) = some .jump ∨ nth? code (m.pc + 1) = some .jumpi) :
    ∃ w k, nth? code m.pc = some (.push w (offset code k)) ∧
      jumpTarget code (offset code k) = some k ∧
      Machine.Reaches cd code m 3 (pushed m (offset code k)) := by
  obtain ⟨i, w, a, k, hi, hp, fits, target, ha, _⟩ := assemble_jumpTargets h _ j
  rw [← Nat.succ.inj hi] at hp
  have exactWord : a % 256 ^ (w.val + 1) = a := by
    cases a with
    | zero => rfl
    | succ n =>
      change (if 256 ^ (w.val + 1) ≤ n + 1 then Nat.modCore (n + 1) _ else n + 1) = n + 1
      exact if_neg (Nat.not_le_of_lt fits)
  refine ⟨w, k, ha.symm ▸ hp, ha.symm ▸ target, ?_⟩
  have step : m.step cd code = some (.next (pushed m a)) := by
    rw [Machine.step, if_pos (Nat.le_of_lt room), hp]
    change Machine.bounded (.next (pushed m (a % 256 ^ (w.val + 1)))) = _
    rw [exactWord, Machine.bounded, if_pos (show (pushed m a).stack.length ≤ 1024 from room)]
  have path := Machine.Reaches.step step (.refl _)
  rw [Machine.gasBound, hp] at path
  rw [ha]
  exact path

/-- Starting at the PUSH before any assembled JUMP, two steps reach the
resolved destination with the original stack, memory and storage. -/
theorem assemble_jump (h : assemble f = some code) (cd : CallData) (m : Machine)
    (room : m.stack.length < 1024) (j : nth? code (m.pc + 1) = some .jump) :
    ∃ w k, nth? code m.pc = some (.push w (offset code k)) ∧
      jumpTarget code (offset code k) = some k ∧
      Machine.Reaches cd code m 11 {m with pc := k} := by
  obtain ⟨w, k, immediate, target, push⟩ := pushTarget h cd m room (.inl j)
  let p := pushed m (offset code k)
  have op : nth? code p.pc = some .jump := j
  have step : p.step cd code = some (.next {m with pc := k}) := by
    rw [Machine.step, if_pos (show p.stack.length ≤ 1024 from room), op]
    change ((jumpTarget code (offset code k)).map
      (fun i => Step.next {m with pc := i})).bind Machine.bounded = _
    rw [target]
    exact if_pos (Nat.le_of_lt room)
  have path := Machine.Reaches.step step (.refl _)
  rw [Machine.gasBound, op] at path
  exact ⟨w, k, immediate, target, push.trans path⟩

/-- JUMPI consumes the condition in both cases. A zero condition resumes
at the following instruction index. The resolved destination is still valid. -/
theorem assemble_jumpi (h : assemble f = some code) (cd : CallData) (m : Machine)
    (room : m.stack.length < 1024) {c : Nat} {rest : List Nat} (stack : m.stack = c :: rest)
    (j : nth? code (m.pc + 1) = some .jumpi) :
    ∃ w k, nth? code m.pc = some (.push w (offset code k)) ∧
      jumpTarget code (offset code k) = some k ∧
      Machine.Reaches cd code m 13 {m with pc := if c = 0 then m.pc + 2 else k, stack := rest} := by
  obtain ⟨w, k, immediate, target, push⟩ := pushTarget h cd m room (.inr j)
  let p := pushed m (offset code k)
  have op : nth? code p.pc = some .jumpi := j
  have bound : rest.length ≤ 1024 := by
    rw [stack] at room
    exact Nat.le_of_lt (Nat.le_of_succ_le room)
  have step : p.step cd code =
      some (.next {m with pc := if c = 0 then m.pc + 2 else k, stack := rest}) := by
    rw [Machine.step, if_pos (show p.stack.length ≤ 1024 from room), op]
    change (Machine.exec cd code (pushed m (offset code k)) .jumpi).bind Machine.bounded = _
    unfold pushed
    rw [stack]
    cases c with
    | zero => exact if_pos bound
    | succ n =>
      change ((jumpTarget code (offset code k)).map
        (fun i => Step.next {m with pc := i, stack := rest})).bind Machine.bounded = _
      rw [target]
      exact if_pos bound
  have path := Machine.Reaches.step step (.refl _)
  rw [Machine.gasBound, op] at path
  exact ⟨w, k, immediate, target, push.trans path⟩

end Sonatina.Typed
