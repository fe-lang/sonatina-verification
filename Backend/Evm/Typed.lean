import Backend.Evm.EvmMachine
import Backend.Evm.Reject
import Sonatina.Binding.Label
import Sonatina.Bounce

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
namespace Sonatina.Typed

open Prelude Sonatina.Binding

universe u

/-- Rebase both sides of an open label interface over an opaque stack suffix. -/
def shiftPorts (n : Nat) (K : LabelIntf Nat) : LabelIntf Nat :=
  ⟨K.exp.map (· + n), K.imp.map (· + n)⟩

/-- Entry height, possible fall-through height and open label occurrences.
The index of PUSH, DUP and SWAP is zero-based, as in `Opcode`. -/
inductive Fragment : Nat → Option Nat → LabelIntf Nat → Type where
  /-- Import weakening for an unreachable transfer (e.g. an aborting
  primitive whose empty reply continuation mentions a label). No bytes. -/
  | reserve {h} (j : Nat) : Fragment h (some h) ⟨[], [j]⟩
  | skip {h} : Fragment h (some h) ⟨[], []⟩
  | push0 {h} : Fragment h (some (h + 1)) ⟨[], []⟩
  | pushSymbol {h} (name : String) : Fragment h (some (h + 1)) ⟨[], []⟩
  | push {h} (w : Fin 32) (v : Nat) : Fragment h (some (h + 1)) ⟨[], []⟩
  | plain {h} (op : PlainOp) : Fragment (h + op.pops) (some (h + op.pushes)) ⟨[], []⟩
  | exp {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | host {h} (op : HostOp) : Fragment (h + op.pops) (some (h + op.pushes)) ⟨[], []⟩
  | codecopy {h} : Fragment (h + 3) (some h) ⟨[], []⟩
  | codesize {h} : Fragment h (some (h + 1)) ⟨[], []⟩
  | selfbalance {h} : Fragment h (some (h + 1)) ⟨[], []⟩
  | tload {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩
  | tstore {h} : Fragment (h + 2) (some h) ⟨[], []⟩
  | keccak256 {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩
  | log {h} (n : Fin 5) : Fragment (h + n.val + 2) (some h) ⟨[], []⟩
  | dup {h} (n : Fin 16) (accessible : n.val < h) : Fragment h (some (h + 1)) ⟨[], []⟩
  | swap {h} (n : Fin 16) (accessible : n.val + 1 < h) : Fragment h (some h) ⟨[], []⟩
  | mload {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩
  | mstore {h} : Fragment (h + 2) (some h) ⟨[], []⟩
  | sload {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩
  | sstore {h} : Fragment (h + 2) (some h) ⟨[], []⟩
  | ret {h} : Fragment (h + 2) none ⟨[], []⟩
  | revert {h} : Fragment (h + 2) none ⟨[], []⟩
  | stop {h} : Fragment h none ⟨[], []⟩
  | jumpdest {h} : Fragment h (some h) ⟨[h], []⟩
  | jump {h} (w : Fin 32) : Fragment h none ⟨[], [h]⟩
  | jumpi {h} (w : Fin 32) : Fragment (h + 1) (some h) ⟨[], [h]⟩
  /-- Push a resolved byte address with no transfer of control. -/
  | pushLabel {h} (w : Fin 32) (targetHeight : Nat) : Fragment h (some (h + 1)) ⟨[], [targetHeight]⟩
  /-- Dynamic return. Its target obligation belongs to execution. -/
  | jumpDyn {h} : Fragment (h + 1) none ⟨[], []⟩
  /-- A relative entry shared by callers with different suffix heights.
  The call contract identifies `peak` with the linked callee's maximum. -/
  | callJump (w : Fin 32) (h suffix peak : Nat) : Fragment (h + suffix) none ⟨[], [h]⟩
  /-- Height weakening. The original tree, including its internal labels,
  is shared. Only the external heights and the required peak change. -/
  | shift {pre post K} (n : Nat) : Fragment pre post K →
      Fragment (pre + n) (post.map (· + n)) (shiftPorts n K)
  | seq {pre h post X Y K} : Fragment pre (some h) X → Comp X Y K →
      Fragment h post Y → Fragment pre post K
  /-- Insert a JUMPDEST exporting the next block's entry height. -/
  | block {pre h post X Y K} : Fragment pre none X →
      Comp X ⟨h :: Y.exp, Y.imp⟩ K → Fragment h post Y → Fragment pre post K

variable {pre h : Nat} {post : Option Nat} {X Y K : LabelIntf Nat}

namespace Fragment

abbrev add {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩ := .plain (h := h) .add
abbrev mul {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩ := .plain (h := h) .mul
abbrev sub {h} : Fragment (h + 2) (some (h + 1)) ⟨[], []⟩ := .plain (h := h) .sub
abbrev iszero {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩ := .plain (h := h) .iszero
abbrev calldataload {h} : Fragment (h + 1) (some (h + 1)) ⟨[], []⟩ := .plain (h := h) .calldataload
abbrev pop {h} : Fragment (h + 1) (some h) ⟨[], []⟩ := .plain (h := h) .pop

end Fragment

/-- Fall through to a fragment with no open labels. -/
def Fragment.next (x : Fragment pre (some h) K) (y : Fragment h post ⟨[], []⟩) :
    Fragment pre post K := .seq x .emptyRight y

/-- Prefix a fragment with code that has no open labels. -/
def Fragment.before (x : Fragment pre (some h) ⟨[], []⟩) (y : Fragment h post K) :
    Fragment pre post K := .seq x .emptyLeft y

/-- One absolute byte offset per label occurrence, indexed by entry height. -/
abbrev Addresses := All (fun _ : Nat => Nat)

/-- Only the heights of the ports change. The byte offsets stay absolute. -/
def shiftAddresses (n : Nat) : {I : List Nat} → Addresses I → Addresses (I.map (· + n))
  | [], _ => ⟨⟩
  | _ :: _, i => (i.1, shiftAddresses n i.2)

private def originalAddresses (n : Nat) : (I : List Nat) → Addresses (I.map (· + n)) → Addresses I
  | [], _ => ⟨⟩
  | _ :: I, i => (i.1, originalAddresses n I i.2)

private theorem original_shift (n : Nat) :
    {I : List Nat} → (i : Addresses I) → originalAddresses n I (shiftAddresses n i) = i
  | [], _ => rfl
  | _ :: _, i => congrArg (i.1, ·) (original_shift n i.2)

/-- Composing emitters records the route without nesting host calls.
The right subtree prepends its output to the tail before the left starts. -/
private inductive Emitter : List Nat → Type where
  | skip {I} : Emitter I
  | plain (o : Opcode) : Emitter []
  | address {h} (w : Fin 32) : Emitter [h]
  | branch {h} (w : Fin 32) (o : Opcode) : Emitter [h]
  | relabel {I J} (ports : Addresses J → Addresses I) (body : Emitter I) : Emitter J
  | pair {l r i} (split : Addresses i → Addresses l × Addresses r)
      (left : Emitter l) (right : Emitter r) : Emitter i

private abbrev Output := Option (List Opcode)

private def Emitter.write : {I : List Nat} → Emitter I → Addresses I → List Opcode →
    (Output → Bounce Output) → Bounce Output
  | _, .skip, _, tail, k => k (some tail)
  | _, .plain o, _, tail, k => k (some (o :: tail))
  | _, .address w, i, tail, k =>
    k (if i.1 < 256 ^ (w.val + 1) then some (.push w i.1 :: tail) else none)
  | _, .branch w o, i, tail, k =>
    k (if i.1 < 256 ^ (w.val + 1) then some (.push w i.1 :: o :: tail) else none)
  | _, .relabel ports e, i, tail, k => .more fun _ => e.write (ports i) tail k
  | _, .pair split x y, i, tail, k =>
    let (l, r) := split i
    .more fun _ => y.write r tail fun result => .more fun _ =>
      match result with
      | none => k none
      | some ys => x.write l ys k

private def Emitter.emit {I : List Nat} (e : Emitter I) (i : Addresses I)
    (tail : List Opcode) : Output :=
  (e.write i tail .done).run

private theorem Emitter.continue {I : List Nat} (e : Emitter I) (i : Addresses I)
    (tail : List Opcode) (k : Output → Bounce Output) :
    (e.write i tail k).run = (k (e.emit i tail)).run := by
  unfold emit
  induction e generalizing tail k with
  | relabel ports e ih => exact ih _ _ _
  | pair split x y ix iy =>
    dsimp only [write, Bounce.run]
    rw [iy, iy _ _ (fun result => .more _)]
    dsimp only [Bounce.run]
    cases hy : (y.write (split i).2 tail .done).run with
    | none => rfl
    | some ys => exact ix _ _ _
  | _ => rfl

private theorem Emitter.pair_emit {I J R : List Nat}
    (split : Addresses I → Addresses J × Addresses R) (x : Emitter J) (y : Emitter R)
    (i : Addresses I) (tail : List Opcode) :
    (pair split x y).emit i tail = (y.emit (split i).2 tail).bind (x.emit (split i).1) := by
  let next := fun result : Output => Bounce.more fun _ =>
    match result with
    | none => .done none
    | some ys => x.write (split i).1 ys .done
  change (y.write (split i).2 tail next).run = _
  rw [Emitter.continue]
  cases y.emit (split i).2 tail <;> rfl

private structure Plan (K : LabelIntf Nat) where
  size : Nat
  peak : Nat
  exports : Addresses K.exp
  emitter : Emitter K.imp

private def Plan.emit (p : Plan K) := p.emitter.emit

private def Plan.shift (n : Nat) (p : Plan K) : Plan (shiftPorts n K) :=
  ⟨p.size, p.peak + n, shiftAddresses n p.exports,
    .relabel (originalAddresses n K.imp) p.emitter⟩

private theorem Plan.emit_shift (n : Nat) (p : Plan K) (i : Addresses K.imp) (tail : List Opcode) :
    (p.shift n).emit (shiftAddresses n i) tail = p.emit i tail := by
  change p.emit (originalAddresses n _ (shiftAddresses n i)) tail = _
  rw [original_shift]

private def plain (peak : Nat) (o : Opcode) : Plan ⟨[], []⟩ :=
  ⟨o.size, peak, ⟨⟩, .plain o⟩

private def dest (h pc : Nat) : Plan ⟨[h], []⟩ :=
  ⟨1, h, (pc, ⟨⟩), .plain .jumpdest⟩

private def branch (h peak : Nat) (w : Fin 32) (o : Opcode) : Plan ⟨[], [h]⟩ :=
  ⟨(w.val + 1) + 1 + 1, peak, ⟨⟩, .branch w o⟩

private def combine (x : Plan X) (w : Comp X Y K) (y : Plan Y) : Plan K :=
  let addresses := w.route x.exports y.exports
  ⟨x.size + y.size, Nat.max x.peak y.peak, addresses.1,
    .pair addresses.2 x.emitter y.emitter⟩

private theorem emit_combine (x : Plan X) (w : Comp X Y K) (y : Plan Y) (i : Addresses K.imp)
    (tail : List Opcode) :
    (combine x w y).emit i tail =
    let (l, r) := w.imports x.exports y.exports i
    (y.emit r tail).bind (x.emit l) :=
  Emitter.pair_emit _ _ _ _ _

/-- Thread the absolute PC left to right. Suspend both descent and
resumption so skewed trees use heap frames instead of interpreter frames. -/
private def planAt {α : Type} : {pre : Nat} → {post : Option Nat} → {K : LabelIntf Nat} →
    Fragment pre post K → Nat → (Plan K → Bounce α) → Bounce α
  | h, _, _, .reserve _, _, k => k ⟨0, h, ⟨⟩, .skip⟩
  | h, _, _, .skip, _, k => k ⟨0, h, ⟨⟩, .skip⟩
  | h, _, _, .pushSymbol name, _, k => k (plain (h + 1) (.pushSymbol name))
  | h, _, _, .push0, _, k => k (plain (h + 1) .push0)
  | h, _, _, .push w v, _, k => k (plain (h + 1) (.push w v))
  | _, _, _, .plain (h := h) op, _, k => k (plain (h + Nat.max op.pops op.pushes) (.plain op))
  | _, _, _, .host (h := h) op, _, k => k (plain (h + Nat.max op.pops op.pushes) (.host op))
  | _, _, _, .exp (h := h), _, k => k (plain (h + 2) .exp)
  | _, _, _, .codecopy (h := h), _, k => k (plain (h + 3) .codecopy)
  | _, _, _, .codesize (h := h), _, k => k (plain (h + 1) .codesize)
  | _, _, _, .selfbalance (h := h), _, k => k (plain (h + 1) .selfbalance)
  | _, _, _, .tload (h := h), _, k => k (plain (h + 1) .tload)
  | _, _, _, .tstore (h := h), _, k => k (plain (h + 2) .tstore)
  | _, _, _, .keccak256 (h := h), _, k => k (plain (h + 2) .keccak256)
  | _, _, _, .log (h := h) n, _, k => k (plain (h + n.val + 2) (.log n))
  | h, _, _, .dup n _, _, k => k (plain (h + 1) (.dup n))
  | h, _, _, .swap n _, _, k => k (plain h (.swap n))
  | _, _, _, .mload (h := h), _, k => k (plain (h + 1) .mload)
  | _, _, _, .mstore (h := h), _, k => k (plain (h + 2) .mstore)
  | _, _, _, .sload (h := h), _, k => k (plain (h + 1) .sload)
  | _, _, _, .sstore (h := h), _, k => k (plain (h + 2) .sstore)
  | _, _, _, .ret (h := h), _, k => k (plain (h + 2) .ret)
  | _, _, _, .revert (h := h), _, k => k (plain (h + 2) .revert)
  | h, _, _, .stop, _, k => k (plain h .stop)
  | h, _, _, .jumpdest, pc, k => k (dest h pc)
  | h, _, _, .jump w, _, k => k (branch h (h + 1) w .jump)
  | h + 1, _, _, .jumpi w, _, k => k (branch h (h + 2) w .jumpi)
  | h, _, _, .pushLabel w _, _, k => k ⟨w.val + 1 + 1, h + 1, ⟨⟩, .address w⟩
  | h+1, _, _, .jumpDyn, _, k => k (plain (h+1) .jump)
  | _, _, _, .callJump w h suffix peak, _, k =>
    k (branch h (Nat.max (h + suffix + 1) (peak + suffix)) w .jump)
  | _, _, _, .shift n x, pc, k =>
    .more fun _ => planAt x pc fun p => .more fun _ => k (p.shift n)
  | _, _, _, .seq x w y, pc, k =>
    .more fun _ => planAt x pc fun l =>
    .more fun _ => planAt y (pc + l.size) fun r =>
    .more fun _ => k (combine l w r)
  | _, _, _, .block (h := h) x w y, pc, k =>
    .more fun _ => planAt x pc fun l =>
    let entry := pc + l.size
    .more fun _ => planAt y (entry + 1) fun r =>
    .more fun _ => k (combine l w (combine (dest h entry) .label r))

private def layout (f : Fragment pre post K) (pc : Nat) : Plan K :=
  (planAt f pc .done).run

private theorem planAt_continue {α : Type} (f : Fragment pre post K) (pc : Nat)
    (k : Plan K → Bounce α) : (planAt f pc k).run = (k (layout f pc)).run := by
  induction f generalizing pc α with
  | shift n x ih =>
    unfold layout
    dsimp only [planAt, Bounce.run]
    rw [ih, ih]
    rfl
  | seq _ _ _ ix iy | block _ _ _ ix iy =>
    unfold layout
    dsimp only [planAt, Bounce.run]
    rw [ix, ix]
    dsimp only [Bounce.run]
    rw [iy, iy]
    rfl
  | _ => rfl

private theorem layout_shift (n : Nat) (x : Fragment pre post K) (pc : Nat) :
    layout (x.shift n) pc = (layout x pc).shift n := by
  rw [layout, planAt, Bounce.run, planAt_continue]
  rfl

private theorem layout_seq (x : Fragment pre (some h) X) (w : Comp X Y K)
    (y : Fragment h post Y) (pc : Nat) :
    layout (x.seq w y) pc =
      combine (layout x pc) w (layout y (pc + (layout x pc).size)) := by
  rw [layout, planAt, Bounce.run, planAt_continue, Bounce.run, planAt_continue]
  rfl

private theorem layout_block (x : Fragment pre none X) (w : Comp X ⟨h :: Y.exp, Y.imp⟩ K)
    (y : Fragment h post Y) (pc : Nat) :
    layout (x.block w y) pc =
      combine (layout x pc) w (layout (.seq .jumpdest .label y) (pc + (layout x pc).size)) := by
  rw [layout, planAt, Bounce.run, planAt_continue, Bounce.run, planAt_continue, layout_seq]
  rfl

private inductive Metric where
  | size | peak

@[inline] private def Metric.pick : Metric → Nat → Nat → Nat
  | .size, s, _ => s
  | .peak, _, p => p

/-- Integer-only folds, independent of imports, routing and emission. -/
private def metric (m : Metric) : {pre : Nat} → {post : Option Nat} → {K : LabelIntf Nat} →
    Fragment pre post K → (Nat → Bounce Nat) → Bounce Nat
  | h, _, _, .reserve _, k | h, _, _, .skip, k => k (m.pick 0 h)
  | h, _, _, .pushSymbol _, k => k (m.pick 33 (h+1))
  | h, _, _, .push w _, k | h, _, _, .pushLabel w _, k => k (m.pick (w.val + 1 + 1) (h+1))
  | h, _, _, .push0, k | h, _, _, .dup _ _, k => k (m.pick 1 (h+1))
  | h, _, _, .jump w, k => k (m.pick (w.val + 1 + 1 + 1) (h+1))
  | h + 1, _, _, .jumpi w, k => k (m.pick (w.val + 1 + 1 + 1) (h+2))
  | h+1, _, _, .jumpDyn, k => k (m.pick 1 (h+1))
  | _, _, _, .callJump w h suffix peak, k =>
    k (m.pick (w.val + 1 + 1 + 1) (Nat.max (h + suffix + 1) (peak + suffix)))
  | _, _, _, .shift n x, k =>
    .more fun _ => metric m x fun r => .more fun _ => k (m.pick r (r + n))
  | _, _, _, .seq x _ y, k =>
    .more fun _ => metric m x fun l =>
    .more fun _ => metric m y fun r =>
    .more fun _ => k (m.pick (l + r) (Nat.max l r))
  | _, _, _, .block (h := h) x _ y, k =>
    .more fun _ => metric m x fun l =>
    .more fun _ => metric m y fun r =>
    .more fun _ => k (m.pick (l + (1 + r)) (Nat.max l (Nat.max h r)))
  | _, _, _, .plain (h := h) op, k => k (m.pick 1 (h + Nat.max op.pops op.pushes))
  | _, _, _, .host (h := h) op, k => k (m.pick 1 (h + Nat.max op.pops op.pushes))
  | _, _, _, .log (h := h) n, k => k (m.pick 1 (h + n.val + 2))
  | h, _, _, .codesize, k | h, _, _, .selfbalance, k => k (m.pick 1 (h+1))
  | h+3, _, _, .codecopy, k => k (m.pick 1 (h+3))
  | h+1, _, _, .tload, k => k (m.pick 1 (h+1))
  | h+2, _, _, .exp, k | h+2, _, _, .tstore, k
  | h+2, _, _, .keccak256, k | h+2, _, _, .mstore, k
  | h+2, _, _, .sstore, k | h+2, _, _, .ret, k | h+2, _, _, .revert, k => k (m.pick 1 (h+2))
  | h+1, _, _, .mload, k | h+1, _, _, .sload, k => k (m.pick 1 (h+1))
  | h, _, _, .stop, k | h, _, _, .swap _ _, k | h, _, _, .jumpdest, k => k (m.pick 1 h)

private theorem metric_correct (m : Metric) (f : Fragment pre post K) (pc : Nat)
    (k : Nat → Bounce Nat) :
    (metric m f k).run = (k (m.pick (layout f pc).size (layout f pc).peak)).run := by
  induction f generalizing pc k with
  | shift n x ih =>
    rw [metric, Bounce.run, ih pc, layout_shift]
    cases m <;> rfl
  | seq x _ y ix iy =>
    rw [metric, Bounce.run, ix pc, Bounce.run, iy (pc + (layout x pc).size), layout_seq]
    cases m <;> rfl
  | block x _ y ix iy =>
    rw [metric, Bounce.run, ix pc, Bounce.run, iy (pc + (layout x pc).size + 1), layout_block,
      layout_seq]
    cases m <;> rfl
  | _ => rfl

/-- Fixed before supplying any import addresses, including every jump immediate. -/
def Fragment.byteSize (f : Fragment pre post K) : Nat := (metric .size f .done).run

/-- A structural peak over all blocks including the temporary destination
word pushed by each jump. The entry height is part of the peak. -/
def Fragment.maxStack (f : Fragment pre post K) : Nat := (metric .peak f .done).run

private theorem estimates (f : Fragment pre post K) (pc : Nat) :
    f.byteSize = (layout f pc).size ∧ f.maxStack = (layout f pc).peak :=
  ⟨metric_correct .size f pc .done, metric_correct .peak f pc .done⟩

theorem Fragment.shift_byteSize (n : Nat) (x : Fragment pre post K) :
    (x.shift n).byteSize = x.byteSize := by
  rw [(estimates _ 0).1, layout_shift, (estimates _ 0).1]
  rfl

theorem Fragment.shift_maxStack (n : Nat) (x : Fragment pre post K) :
    (x.shift n).maxStack = x.maxStack + n := by
  rw [(estimates _ 0).2, layout_shift, (estimates _ 0).2]
  rfl

private theorem leMax (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl _

theorem Fragment.entry_le_maxStack (f : Fragment pre post K) : pre ≤ f.maxStack := by
  induction f with
  | shift n _ ih => rw [shift_maxStack]; exact Nat.add_le_add_right ih n
  | seq x w y ih _ =>
    rw [(estimates _ 0).2, layout_seq]
    rw [(estimates _ 0).2] at ih
    exact Nat.le_trans ih (leMax _ _)
  | block x w y ih _ =>
    rw [(estimates _ 0).2, layout_block]
    rw [(estimates _ 0).2] at ih
    exact Nat.le_trans ih (leMax _ _)
  | plain op | host op => exact Nat.add_le_add_left (leMax op.pops op.pushes) _
  | codesize | selfbalance | push0 | push | pushSymbol | dup | jump | jumpi | pushLabel => exact Nat.le_succ _
  | callJump => exact Nat.le_trans (Nat.le_succ _) (leMax _ _)
  | _ => exact Nat.le_refl _

theorem Fragment.seq_cost (x : Fragment pre (some h) X) (w : Comp X Y K)
    (y : Fragment h post Y) :
    (x.seq w y).byteSize = x.byteSize + y.byteSize ∧
    (x.seq w y).maxStack = Nat.max x.maxStack y.maxStack := by
  have l := estimates x 0
  have r := estimates y (0 + (layout x 0).size)
  have p := estimates (x.seq w y) 0
  rw [p.1, p.2, l.1, l.2, r.1, r.2, layout_seq]
  exact ⟨rfl, rfl⟩

theorem Fragment.block_cost (x : Fragment pre none X) (w : Comp X ⟨h :: Y.exp, Y.imp⟩ K)
    (y : Fragment h post Y) :
    (x.block w y).byteSize = x.byteSize + (1 + y.byteSize) ∧
    (x.block w y).maxStack = Nat.max x.maxStack y.maxStack := by
  have l := estimates x 0
  have r := estimates y (0 + (layout x 0).size + 1)
  have p := estimates (x.block w y) 0
  rw [p.1, p.2, l.1, l.2, r.1, r.2, layout_block, layout_seq]
  exact ⟨rfl, congrArg (Nat.max _) (Nat.max_eq_right (r.2 ▸ y.entry_le_maxStack))⟩

/-- Assembly failures are at the root because byte positions and peak height
are properties of the complete linked program. -/
def assembleExcept (f : Fragment pre post ⟨[], []⟩) : Checked (List Opcode) :=
  let plan := layout f 0
  if plan.peak ≤ 1024 then
    match plan.emit ⟨⟩ [] with
    | some code => .ok code
    | none => .error ⟨[], .jumpWidthOverflow⟩
  else .error ⟨[], .stackLimit⟩

/-- Forget diagnostics when only successful assembly is observed. -/
def assemble (f : Fragment pre post ⟨[], []⟩) : Option (List Opcode) :=
  (assembleExcept f).toOption

private theorem assemble_eq (f : Fragment pre post ⟨[], []⟩) :
    assemble f =
      if (layout f 0).peak ≤ 1024 then (layout f 0).emit ⟨⟩ [] else none := by
  dsimp only [assemble, assembleExcept]
  split
  · cases (layout f 0).emit ⟨⟩ [] <;> rfl
  · rfl

theorem assembleExcept_iff {f : Fragment pre post ⟨[], []⟩} {code : List Opcode} :
    assembleExcept f = .ok code ↔ assemble f = some code := by
  unfold assemble
  cases assembleExcept f with
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | ok xs =>
    constructor
    · intro h; cases h; rfl
    · intro h; change some xs = some code at h; cases h; rfl

theorem assembleExcept_ok {f : Fragment pre post ⟨[], []⟩} {code : List Opcode}
    (h : assembleExcept f = .ok code) : assemble f = some code := assembleExcept_iff.mp h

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
  rw [emit_combine, emit_combine _ _ (combine _ _ _)]
  dsimp only
  rw [emit_combine]
  refine Eq.trans ?_ ((congrArg emit routes).trans (Option.bind_assoc _ _ _).symm)
  have both (v : Output) (a : Addresses U.imp) :
      v.bind ((combine x w y).emit a) =
        v.bind (fun ys => (y.emit (w.imports x.exports y.exports a).2 ys).bind
          (x.emit (w.imports x.exports y.exports a).1)) := by
    cases v with
    | none => rfl
    | some ys => exact emit_combine x w y a ys
  exact both _ _

private theorem layoutAssoc (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z K) (z : Fragment k post Z) (pc : Nat) :
    (layout ((x.seq w y).seq t z) pc).Agrees (layout (x.seqAssoc w y t z) pc) := by
  let a := layout x pc
  let b := layout y (pc + a.size)
  let p := w.assoc t
  rw [Fragment.seqAssoc, layout_seq, layout_seq, layout_seq, layout_seq]
  change (combine (combine a w b) t (layout z (pc + (a.size + b.size)))).Agrees
    (combine a p.2.1 (combine b p.2.2 (layout z (pc + a.size + b.size))))
  rw [Nat.add_assoc]
  exact combineAssoc _ _ _ _ _

theorem Fragment.seqAssoc_cost (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z K) (z : Fragment k post Z) :
    ((x.seq w y).seq t z).byteSize = (x.seqAssoc w y t z).byteSize ∧
    ((x.seq w y).seq t z).maxStack = (x.seqAssoc w y t z).maxStack := by
  have h := layoutAssoc x w y t z 0
  have a := estimates ((x.seq w y).seq t z) 0
  have b := estimates (x.seqAssoc w y t z) 0
  exact ⟨a.1.trans (h.1.trans b.1.symm), a.2.trans (h.2.1.trans b.2.symm)⟩

/-- The result, including immediate-width and stack-height rejection, is
independent of how the consecutive pieces are grouped. -/
theorem assemble_seqAssoc (x : Fragment pre (some h) X) (w : Comp X Y U)
    (y : Fragment h (some k) Y) (t : Comp U Z ⟨[], []⟩) (z : Fragment k post Z) :
    assemble ((x.seq w y).seq t z) = assemble (x.seqAssoc w y t z) := by
  have p := layoutAssoc x w y t z 0
  rw [assemble_eq, assemble_eq, p.2.1, p.2.2.2]

/-- Byte address of a genuine instruction boundary, relative to the block's base. -/
private def Marks (pc : Nat) (code : List Opcode) (a : Nat) : Prop :=
  ∃ k, nth? code k = some .jumpdest ∧ pc + offset code k = a

set_option backward.match.sparseCases false in
/-- A raw return jump needs a target supplied by the calling convention.
All other transfers carry a statically resolved label. -/
def Fragment.Direct : {pre : Nat} → {post : Option Nat} → {K : LabelIntf Nat} →
    Fragment pre post K → Prop
  | _, _, _, .jumpDyn => False
  | _, _, _, .shift _ x => x.Direct
  | _, _, _, .seq x _ y => x.Direct ∧ y.Direct
  | _, _, _, .block x _ y => x.Direct ∧ y.Direct
  | _, _, _, _ => True

private def Jumps (P : Nat → Prop) (code : List Opcode) (direct : Prop := True) : Prop :=
  ∀ j, (nth? code j = some .jump ∧ direct) ∨ nth? code j = some .jumpi →
    ∃ i w a, j = i + 1 ∧ nth? code i = some (.push w a) ∧ a < 256 ^ (w.val + 1) ∧ P a

private theorem appendAssoc (xs ys zs : List Opcode) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem Emitter.append_tail {I : List Nat} (e : Emitter I) (i : Addresses I)
    (tail : List Opcode) :
    e.emit i tail = (e.emit i []).map (· ++ tail) := by
  induction e generalizing tail with
  | skip | plain => rfl
  | relabel _ _ ih => exact ih _ _
  | address w | branch w =>
    by_cases h : i.1 < 256 ^ (w.val + 1)
    all_goals dsimp only [emit, write]
    all_goals first | rw [if_pos h, if_pos h]; rfl | rw [if_neg h, if_neg h]; rfl
  | pair split x y ix iy =>
    rw [pair_emit,pair_emit,iy]
    cases y.emit (split i).2 [] with
    | none => rfl
    | some ys =>
      change x.emit _ (ys ++ tail) = (x.emit _ ys).map _
      rw [ix,ix _ ys]
      cases x.emit (split i).1 [] with
      | none => rfl
      | some xs => exact congrArg some (appendAssoc xs ys tail).symm

private theorem appendNil (xs : List Opcode) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem sizeAppend (xs ys : List Opcode) :
    codeSize (xs ++ ys) = codeSize xs + codeSize ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, codeSize_cons, ih, codeSize_cons, Nat.add_assoc]

private theorem earlier (xs ys : List Opcode) (j : Nat) (h : j < xs.length) :
    nth? (xs ++ ys) j = nth? xs j ∧ offset (xs ++ ys) j = offset xs j := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have p := ih j (Nat.lt_of_succ_lt_succ h)
      refine ⟨p.1, ?_⟩
      rw [List.cons_append, offset_cons_succ, offset_cons_succ, p.2]

private theorem later (xs ys : List Opcode) (j : Nat) :
    nth? (xs ++ ys) (xs.length + j) = nth? ys j ∧
    offset (xs ++ ys) (xs.length + j) = codeSize xs + offset ys j := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.zero_add, show codeSize [] = 0 from rfl, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_add, codeSize_cons, Nat.add_assoc]
    refine ⟨ih.1, ?_⟩
    rw [List.cons_append, offset_cons_succ, ih.2]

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
    {A B D : Prop} (h : Jumps P xs A) (g : Jumps P ys B) (l : D → A) (r : D → B) :
    Jumps P (xs ++ ys) D := by
  intro j hj
  cases Nat.lt_or_ge j xs.length with
  | inl lt =>
    rw [(earlier xs ys j lt).1] at hj
    obtain ⟨i, w, a, hi, push, ok⟩ := h j (hj.imp_left fun e => ⟨e.1, l e.2⟩)
    exact ⟨i, w, a, hi, (earlier xs ys i (inBounds push)).1.trans push, ok⟩
  | inr le =>
    obtain ⟨k, rfl⟩ := Nat.le.dest le
    rw [(later xs ys k).1] at hj
    obtain ⟨i, w, a, rfl, push, ok⟩ := g k (hj.imp_left fun e => ⟨e.1, r e.2⟩)
    exact ⟨xs.length + i, w, a, rfl, (later xs ys i).1.trans push, ok⟩

private theorem resolve {code : List Opcode} {a : Nat} (h : Marks 0 code a) :
    ∃ k, jumpTarget code a = some k ∧ offset code k = a ∧ nth? code k = some .jumpdest := by
  obtain ⟨k, hk, ha⟩ := h
  have hit : jumpTarget code a = some k := by
    rw [← ha, Nat.zero_add, jumpTarget, indexAt_offset code k .jumpdest hk]
    exact if_pos hk
  exact ⟨k, hit, jumpTarget_spec hit⟩

private abbrev Good (P : Nat → Prop) (_ : Nat) (a : Nat) : Prop := P a

private theorem good_shift (n : Nat) {P : Nat → Prop} :
    {I : List Nat} → {i : Addresses I} →
      AllHolds (Good P) i → AllHolds (Good P) (shiftAddresses n i)
  | [], _, _ => True.intro
  | _ :: _, i, h => ⟨h.1, good_shift n (i := i.2) h.2⟩

private theorem good_original (n : Nat) {P : Nat → Prop} :
    (I : List Nat) → {i : Addresses (I.map (· + n))} →
      AllHolds (Good P) i → AllHolds (Good P) (originalAddresses n I i)
  | [], _, _ => True.intro
  | _ :: I, i, h => ⟨h.1, good_original n I (i := i.2) h.2⟩

/-- Exports must designate local instructions. A jump may instead use an
import. Quantifying over the ambient set of valid targets lets each child
use the other's exports in the very same composition, even in a cycle. -/
private def Valid (pc : Nat) (p : Plan K) (direct : Prop := True) : Prop :=
  ∀ i tail out, p.emit i tail = some out →
    ∃ code, out = code ++ tail ∧ codeSize code = p.size ∧
      AllHolds (Good (Marks pc code)) p.exports ∧
      ∀ P : Nat → Prop, (∀ a, Marks pc code a → P a) →
        AllHolds (Good P) i → Jumps P code direct

private theorem noJump (P : Nat → Prop) (o : Opcode)
    (hn : o ≠ .jump) (hi : o ≠ .jumpi) : Jumps P [o] := by
  intro j hj
  cases j with
  | zero =>
    cases hj with
    | inl e => exact False.elim (hn (Option.some.inj e.1))
    | inr e => exact False.elim (hi (Option.some.inj e))
  | succ j => exact hj.elim (fun e => nomatch e.1) (fun e => nomatch e)

private theorem plain_valid (pc peak : Nat) (o : Opcode)
    (hn : o ≠ .jump) (hi : o ≠ .jumpi) : Valid pc (plain peak o) := by
  intro i tail out h
  exact ⟨[o], (Option.some.inj h).symm, codeSize_cons o [], True.intro, fun P _ _ => noJump P o hn hi⟩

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
    · rw [codeSize_cons, codeSize_cons, sz]
      rfl
    intro P _ valid j hj
    cases j with
    | zero => cases hj with
      | inl e => cases e.1
      | inr e => cases e
    | succ j =>
      cases j with
      | zero => exact ⟨0, w, i.1, rfl, rfl, fits, valid.1⟩
      | succ j => exact hj.elim (fun e => nomatch e.1) (fun e => nomatch e)
  · cases e

private theorem combine_valid {pc : Nat} {x : Plan X} {y : Plan Y} (w : Comp X Y K)
    {A B D : Prop} (hx : Valid pc x A) (hy : Valid (pc + x.size) y B)
    (l : D → A) (r : D → B) : Valid pc (combine x w y) D := by
  intro i tail out emitted
  let args := w.imports x.exports y.exports i
  rw [emit_combine] at emitted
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
      (jy P (fun _ m => mark _ (Marks.right (by rw [sx]; exact m))) routed.2) l r

private theorem layout_valid (f : Fragment pre post K) (pc : Nat) : Valid pc (layout f pc) f.Direct := by
  induction f generalizing pc with
  | shift n x ih =>
    rw [layout_shift]
    intro i tail out e
    obtain ⟨xs,h,size,marks,jumps⟩ := ih pc (originalAddresses n _ i) tail out e
    exact ⟨xs,h,size,good_shift n marks, fun P loc hi => jumps P loc (good_original n _ hi)⟩
  | reserve | skip =>
    intro i tail out e
    refine ⟨[], (Option.some.inj e).symm, rfl, True.intro, ?_⟩
    intro P _ _ j hj
    exact hj.elim (fun e => nomatch e.1) (fun e => nomatch e)
  | pushLabel w _ =>
    intro i tail out e
    change (if i.1 < 256 ^ (w.val + 1) then some (.push w i.1 :: tail) else none) =
      some out at e
    split at e
    · exact ⟨[.push w i.1], (Option.some.inj e).symm, codeSize_cons _ [], True.intro,
        fun P _ _ => noJump P _ (fun h => nomatch h) (fun h => nomatch h)⟩
    · cases e
  | jumpDyn =>
    intro i tail out e
    refine ⟨[.jump], (Option.some.inj e).symm, rfl, True.intro, ?_⟩
    intro P _ _ j hj
    cases hj with
    | inl e => exact False.elim e.2
    | inr e => cases j <;> cases e
  | callJump => exact branch_valid _ _ _ _ _ rfl
  | jumpdest => exact dest_valid _ _
  | jump | jumpi => exact branch_valid _ _ _ _ _ rfl
  | seq _ w _ ih₁ ih₂ => rw [layout_seq]; exact combine_valid w (ih₁ pc) (ih₂ _) And.left And.right
  | block _ w _ ih₁ ih₂ =>
    rw [layout_block, layout_seq]
    exact combine_valid w (ih₁ pc)
      (combine_valid .label (dest_valid _ _) (ih₂ _) (fun _ => True.intro) id)
      And.left And.right
  | _ => exact plain_valid _ _ _ (fun e => nomatch e) (fun e => nomatch e)

variable {f : Fragment pre post ⟨[], []⟩} {code : List Opcode}

private theorem closed (h : assemble f = some code) :
    f.maxStack ≤ 1024 ∧ codeSize code = f.byteSize ∧ Jumps (Marks 0 code) code f.Direct := by
  rw [assemble_eq] at h
  split at h
  · rename_i peak
    obtain ⟨xs, e, size, _, jumps⟩ := layout_valid f 0 ⟨⟩ [] code h
    rw [appendNil] at e
    subst code
    rw [(estimates f 0).2, (estimates f 0).1]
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

/-- Every JUMPI and every JUMP in a direct fragment follows a PUSH of an
in-range byte address that the machine resolves to an actual JUMPDEST. -/
theorem assemble_jumpTargets (h : assemble f = some code) (j : Nat)
    (hj : (nth? code j = some .jump ∧ f.Direct) ∨ nth? code j = some .jumpi) :
    ∃ i w a k, j = i + 1 ∧ nth? code i = some (.push w a) ∧ a < 256 ^ (w.val + 1) ∧
      jumpTarget code a = some k ∧ offset code k = a ∧ nth? code k = some .jumpdest := by
  obtain ⟨i, w, a, hi, push, fits, mark⟩ := (closed h).2.2 j hj
  obtain ⟨k, ok⟩ := resolve mark
  exact ⟨i, w, a, k, hi, push, fits, ok⟩

private def pushed (m : Machine) (a : Nat) : Machine :=
  {m with pc := m.pc + 1, stack := a :: m.stack}

/-- A checked PUSH immediate reaches the stack without truncation. -/
theorem immediate_exact {w : Fin 32} {a : Nat} (fits : a < 256 ^ (w.val + 1)) :
    a % 256 ^ (w.val + 1) = a := by
  cases a with
  | zero => rfl
  | succ n =>
    change (if 256 ^ (w.val + 1) ≤ n + 1 then Nat.modCore (n + 1) _ else n + 1) = n + 1
    exact if_neg (Nat.not_le_of_lt fits)

private theorem pushTarget (h : assemble f = some code) (cd : CallData) (m : Machine)
    (room : m.stack.length < 1024)
    (j : (nth? code (m.pc + 1) = some .jump ∧ f.Direct) ∨ nth? code (m.pc + 1) = some .jumpi) :
    ∃ w k, nth? code m.pc = some (.push w (offset code k)) ∧
      jumpTarget code (offset code k) = some k ∧
      Machine.Reaches cd code m 3 (pushed m (offset code k)) := by
  obtain ⟨i, w, a, k, hi, hp, fits, target, ha, _⟩ := assemble_jumpTargets h _ j
  rw [← Nat.succ.inj hi] at hp
  have exactWord := immediate_exact fits
  refine ⟨w, k, ha.symm ▸ hp, ha.symm ▸ target, ?_⟩
  have step : m.step cd code = some (.next (pushed m a)) := by
    rw [Machine.step, if_pos (Nat.le_of_lt room), hp]
    change Machine.bounded (.next (pushed m (a % 256 ^ (w.val + 1)))) = _
    rw [exactWord, Machine.bounded, if_pos (show (pushed m a).stack.length ≤ 1024 from room)]
  have path := Machine.Reaches.step step (.refl _)
  rw [Machine.gasBound, hp] at path
  rw [ha]
  exact path

/-- Starting at the PUSH before a statically linked JUMP, two steps reach the
resolved destination with the original stack, memory and storage. -/
theorem assemble_jump (h : assemble f = some code) (cd : CallData) (m : Machine)
    (room : m.stack.length < 1024) (j : nth? code (m.pc + 1) = some .jump)
    (direct : f.Direct) :
    ∃ w k, nth? code m.pc = some (.push w (offset code k)) ∧
      jumpTarget code (offset code k) = some k ∧
      Machine.Reaches cd code m 11 {m with pc := k} := by
  obtain ⟨w, k, immediate, target, push⟩ := pushTarget h cd m room (.inl ⟨j, direct⟩)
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

/-! ## Placement inside a running program -/

/-- A single ordinary instruction with the given peak, at every base address. -/
def Single (x : Fragment pre post ⟨[], []⟩) (o : Opcode) (peak : Nat) : Prop :=
  layout x = fun _ => plain peak o

theorem Single.host (op : HostOp) :
    Single (.host (h := h) op) (.host op) (h + Nat.max op.pops op.pushes) := rfl

theorem Single.plain (op : PlainOp) :
    Single (.plain (h := h) op) (.plain op) (h + Nat.max op.pops op.pushes) := rfl

theorem Single.stop : Single (.stop (h := h)) .stop h := rfl

theorem Single.exp : Single (.exp (h := h)) .exp (h + 2) := rfl

theorem Single.codecopy : Single (.codecopy (h := h)) .codecopy (h + 3) := rfl

theorem Single.codesize : Single (.codesize (h := h)) .codesize (h + 1) := rfl

theorem Single.selfbalance : Single (.selfbalance (h := h)) .selfbalance (h + 1) := rfl

theorem Single.tload : Single (.tload (h := h)) .tload (h + 1) := rfl

theorem Single.tstore : Single (.tstore (h := h)) .tstore (h + 2) := rfl

theorem Single.keccak256 : Single (.keccak256 (h := h)) .keccak256 (h + 2) := rfl

theorem Single.log (n : Fin 5) : Single (.log (h := h) n) (.log n) (h + n.val + 2) := rfl

theorem Single.sload : Single (.sload (h := h)) .sload (h + 1) := rfl

theorem Single.sstore : Single (.sstore (h := h)) .sstore (h + 2) := rfl

variable {pc stop a : Nat} {w : Fin 32}

/-- A fragment occupies the half-open range of opcode indices `[pc, stop)`
in the actual program. Imports and exports are absolute byte offsets. The
emitter receives the actual code suffix and the peak includes transient pushes. -/
def Placed (f : Fragment pre post K) (code : List Opcode) (pc stop : Nat)
    (i : Addresses K.imp) : Prop :=
  let p := layout f (offset code pc)
  p.peak ≤ 1024 ∧ ∃ before out tail, code = before ++ out ∧ pc = before.length ∧
    stop + tail.length = code.length ∧ p.emit i tail = some out

/-- Successful placement bounds the live entry stack in the enclosing program. -/
theorem Placed.entry {x : Fragment pre post K} {i : Addresses K.imp}
    (p : Placed x code pc stop i) : pre ≤ 1024 := by
  have peak := p.1
  rw [← (estimates x _).2] at peak
  exact Nat.le_trans x.entry_le_maxStack peak

/-- Runtime entry points published by a fragment at opcode index `pc`. -/
def Fragment.exportsAt (f : Fragment pre post K) (code : List Opcode) (pc : Nat) :
    Addresses K.exp := (layout f (offset code pc)).exports

theorem assemble_placed (h : assemble f = some code) :
    Placed f code 0 code.length ⟨⟩ := by
  unfold Placed
  rw [offset_zero]
  rw [assemble_eq] at h
  split at h
  · exact ⟨by assumption, [], code, [], rfl, rfl, rfl, h⟩
  · cases h

private theorem appendedLength (xs ys : List Opcode) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]

private theorem suffixLength {l r : Nat} (n : Nat) (e : l + n = r + n) : l = r := by
  induction n with
  | zero => exact e
  | succ _ ih => exact ih (Nat.succ.inj e)

private theorem Placed.localCode {x : Fragment pre post K} {i : Addresses K.imp}
    (p : Placed x code pc stop i) (ops : List Opcode)
    (op : ∀ tail, (layout x (offset code pc)).emit i tail = some (ops ++ tail)) :
    (∀ j o, nth? ops j = some o → nth? code (pc + j) = some o) ∧
    stop = pc + ops.length := by
  obtain ⟨_, before, out, tail, eq, start, endPc, em⟩ := p
  rw [op] at em
  cases em
  constructor
  · intro j o found
    rw [eq, start, (later before _ j).1, (earlier ops tail j (inBounds found)).1, found]
  · apply suffixLength tail.length
    rw [endPc, eq, start, appendedLength, appendedLength, Nat.add_assoc]

/-- Empty code preserves its position in every layout. -/
theorem Placed.skip (p : Placed (.skip (h := h)) code pc stop ⟨⟩) : pc = stop :=
  (p.localCode [] (fun _ => rfl)).2.symm

theorem Placed.reserve {j a : Nat} (p : Placed (.reserve (h := h) j) code pc stop (a,⟨⟩)) :
    pc = stop := (p.localCode [] (fun _ => rfl)).2.symm

theorem Placed.op {x : Fragment pre post ⟨[], []⟩} {o : Opcode} {peak : Nat}
    (p : Placed x code pc stop ⟨⟩) (h : Single x o peak) :
    nth? code pc = some o ∧ stop = pc + 1 ∧ peak ≤ 1024 := by
  unfold Single at h
  have q := p.localCode [o] (fun _ => by rw [h]; rfl)
  have r := p.1
  rw [h] at r
  exact ⟨q.1 0 _ rfl, q.2, r⟩

private theorem Placed.branchOp {x : Fragment pre post ⟨[], [h]⟩}
    (p : Placed x code pc stop (a, ⟨⟩)) (o : Opcode) (peak : Nat)
    (b : layout x = fun _ => branch h peak w o) :
    nth? code pc = some (.push w a) ∧ nth? code (pc + 1) = some o ∧
    a < 256 ^ (w.val + 1) ∧ peak ≤ 1024 ∧ stop = pc + 2 := by
  have bound := p.1
  rw [b] at bound
  have fits : a < 256 ^ (w.val + 1) := by
    obtain ⟨_, _, out, tail, _, _, _, em⟩ := p
    rw [b] at em
    change (if a < 256 ^ (w.val + 1) then some (.push w a :: o :: tail) else none) =
      some out at em
    split at em
    · assumption
    · cases em
  have q := p.localCode [.push w a, o] (fun _ => by rw [b]; exact if_pos fits)
  exact ⟨q.1 0 _ rfl, q.1 1 _ rfl, fits, bound, q.2⟩

theorem Placed.jump (p : Placed (.jump (h := h) w) code pc stop (a, ⟨⟩)) :
    nth? code pc = some (.push w a) ∧ nth? code (pc + 1) = some .jump ∧
    a < 256 ^ (w.val + 1) ∧ h + 1 ≤ 1024 ∧ stop = pc + 2 :=
  p.branchOp _ _ rfl

theorem Placed.jumpi (p : Placed (.jumpi (h := h) w) code pc stop (a, ⟨⟩)) :
    nth? code pc = some (.push w a) ∧ nth? code (pc + 1) = some .jumpi ∧
    a < 256 ^ (w.val + 1) ∧ h + 2 ≤ 1024 ∧ stop = pc + 2 :=
  p.branchOp _ _ rfl

theorem Placed.pushLabel {targetHeight : Nat}
    (p : Placed (.pushLabel (h := h) w targetHeight) code pc stop (a, ⟨⟩)) :
    nth? code pc = some (.push w a) ∧ a < 256 ^ (w.val + 1) ∧
    h + 1 ≤ 1024 ∧ stop = pc + 1 := by
  have fits : a < 256 ^ (w.val + 1) := by
    obtain ⟨_, _, out, tail, _, _, _, em⟩ := p
    change (if a < 256 ^ (w.val + 1) then some (.push w a :: tail) else none) =
      some out at em
    split at em
    · assumption
    · cases em
  have q := p.localCode [.push w a] (fun _ => if_pos fits)
  exact ⟨q.1 0 _ rfl, fits, p.1, q.2⟩

theorem Placed.callJump {suffix peak : Nat}
    (p : Placed (.callJump w h suffix peak) code pc stop (a, ⟨⟩)) :
    nth? code pc = some (.push w a) ∧ nth? code (pc + 1) = some .jump ∧
    a < 256 ^ (w.val + 1) ∧ h + suffix + 1 ≤ 1024 ∧ stop = pc + 2 := by
  obtain ⟨push, jump, fit, bound, endPc⟩ :=
    p.branchOp .jump (Nat.max (h + suffix + 1) (peak + suffix)) (w := w) rfl
  exact ⟨push, jump, fit, Nat.le_trans (leMax _ _) bound, endPc⟩

private theorem boundary (xs ys : List Opcode) :
    offset (xs ++ ys) xs.length = codeSize xs := by
  have h := (later xs ys 0).2
  rw [offset_zero] at h
  exact h

private theorem maxRight (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_not_le (by assumption)

theorem Placed.callPeak {suffix peak : Nat}
    (p : Placed (.callJump w h suffix peak) code pc stop (a, ⟨⟩)) : peak + suffix ≤ 1024 :=
  Nat.le_trans (maxRight (h + suffix + 1) _) p.1

theorem Placed.peak {x : Fragment pre post K} {i : Addresses K.imp}
    (p : Placed x code pc stop i) : x.maxStack ≤ 1024 := by
  rw [(estimates x (offset code pc)).2]
  exact p.1

/-- Reindexing the stack preserves the emitted stream for every byte offset,
including jump-width rejection, open imports and an arbitrary continuation. -/
theorem Fragment.shift_emit (n : Nat) (x : Fragment pre post K) (off : Nat)
    (i : Addresses K.imp) (tail : List Opcode) :
    (layout (x.shift n) off).emit (shiftAddresses n i) tail = (layout x off).emit i tail := by
  rw [layout_shift, Plan.emit_shift]

theorem Fragment.shift_exportsAt (n : Nat) (x : Fragment pre post K) :
    (x.shift n).exportsAt code pc = shiftAddresses n (x.exportsAt code pc) := by
  rw [Fragment.exportsAt, layout_shift]
  rfl

/-- The caller supplies only the remaining room, as checked by `callJump`. -/
theorem Placed.shift {n : Nat} {x : Fragment pre post K} {i : Addresses K.imp}
    (p : Placed x code pc stop i) (room : x.maxStack + n ≤ 1024) :
    Placed (x.shift n) code pc stop (shiftAddresses n i) := by
  obtain ⟨_, before, out, tail, eq, first, last, em⟩ := p
  rw [← Fragment.shift_maxStack, (estimates _ (offset code pc)).2] at room
  exact ⟨room, before, out, tail, eq, first, last, (x.shift_emit n _ i tail).trans em⟩

theorem Placed.unshift {n : Nat} {x : Fragment pre post K} {i : Addresses K.imp}
    (p : Placed (x.shift n) code pc stop (shiftAddresses n i)) :
    Placed x code pc stop i := by
  obtain ⟨bound, before, out, tail, eq, first, last, em⟩ := p
  rw [layout_shift] at bound
  exact ⟨Nat.le_trans (Nat.le_add_right _ n) bound, before, out, tail, eq, first, last,
    (x.shift_emit n _ i tail).symm.trans em⟩

variable {i : Addresses K.imp}

/-- Split the actual emission at the opcode index corresponding to its byte
boundary. Leaving the postcondition of the left child unconstrained also
covers a terminating instruction followed by a labeled entry point. -/
private theorem Placed.divide {z : Fragment pre post K} {q : Option Nat}
    (p : Placed z code pc stop i) (x : Fragment pre q X) (b : Comp X Y K)
    (y : Fragment h post Y)
    (shape : let pos := offset code pc
             let l := layout x pos
             layout z pos = combine l b (layout y (pos + l.size))) :
    ∃ mid,
      let inputs := b.imports (x.exportsAt code pc) (y.exportsAt code mid) i
      z.exportsAt code pc = b.exports (x.exportsAt code pc) (y.exportsAt code mid) ∧
      Placed x code pc mid inputs.1 ∧ Placed y code mid stop inputs.2 := by
  let pos := offset code pc
  let l := layout x pos
  let r := layout y (pos + l.size)
  let inputs := b.imports l.exports r.exports i
  obtain ⟨bound, before, out, tail, eq, start, endPc, em⟩ := p
  rw [shape] at bound em
  change Nat.max l.peak r.peak ≤ 1024 at bound
  rw [emit_combine] at em
  change (r.emit inputs.2 tail).bind (l.emit inputs.1) = some out at em
  cases he : r.emit inputs.2 tail with
  | none => rw [he] at em; cases em
  | some middle =>
    rw [he] at em
    obtain ⟨xs, ex, sx, _⟩ := layout_valid x pos inputs.1 middle out em
    have cut : code = (before ++ xs) ++ middle := by rw [appendAssoc, ← ex, ← eq]
    have shifted : offset code (before ++ xs).length = pos + l.size := by
      unfold pos
      rw [start, cut, boundary, appendAssoc, boundary, sizeAppend, sx]
    have length : (before ++ xs).length + middle.length = code.length := by
      rw [cut, appendedLength (before ++ xs) middle]
    refine ⟨(before ++ xs).length, ?_⟩
    dsimp only [Placed, Fragment.exportsAt]
    rw [shifted]
    refine ⟨?_, ?_⟩
    · rw [shape]; rfl
    exact ⟨⟨Nat.le_trans (leMax _ _) bound, before, out, middle, eq, start, length, em⟩,
           ⟨Nat.le_trans (maxRight _ _) bound, before ++ xs, middle, tail,
             cut, rfl, endPc, he⟩⟩

/-- Expose the placement of both children at the addresses determined by
their actual sibling exports and the composition witness. -/
theorem Placed.seq {x : Fragment pre (some h) X} {b : Comp X Y K} {y : Fragment h post Y}
    (p : Placed (x.seq b y) code pc stop i) :
    ∃ mid,
      let inputs := b.imports (x.exportsAt code pc) (y.exportsAt code mid) i
      (x.seq b y).exportsAt code pc = b.exports (x.exportsAt code pc) (y.exportsAt code mid) ∧
      Placed x code pc mid inputs.1 ∧ Placed y code mid stop inputs.2 :=
  p.divide x b y (layout_seq _ _ _ _)

variable {I J R T : List Nat}

private theorem orderedMerge (s : Split R J T) (r : Addresses R) (j : Addresses J) :
    BagSplit.merge (.ordered s) r j = s.merge r j := by
  dsimp only [Bag.ordered, BagSplit.merge]
  rw [Perm.applyInv_refl, Perm.applyInv_refl, Perm.apply_refl]

private theorem orderedSplit (c : Cover R J T) (t : Addresses T) :
    Bag.split (.ordered c) t = c.split t := by
  dsimp only [Bag.ordered, Bag.split]
  rw [Perm.applyInv_refl, Perm.apply_refl, Perm.apply_refl]

/-- Closing the empty side of an ordered split preserves the caller's addresses. -/
theorem passMerge : {I : List Nat} → (i : Addresses I) →
    (Split.allRight I).flip.merge i ⟨⟩ = i
  | [], _ => rfl
  | _ :: _, i => congrArg (i.1, ·) (passMerge i.2)

/-- A child with no references leaves every address available to its sibling. -/
theorem passSplit : {I : List Nat} → (i : Addresses I) →
    (Cover.allRight I).split i = (⟨⟩, i)
  | [], _ => rfl
  | _ :: _, i => congrArg (fun p : _ × _ => (p.1, i.1, p.2)) (passSplit i.2)

private theorem parallelImports {X Y K : LabelIntf Nat} (s : Split X.exp Y.exp K.exp)
    (c : Cover X.imp Y.imp K.imp) (l : Addresses X.exp) (r : Addresses Y.exp)
    (i : Addresses K.imp) :
    (Comp.parallel (A := X) (B := Y) (C := K) s c).imports l r i = c.split i := by
  dsimp only [Comp.parallel, Comp.ordered, Binds.pass, Binds.ordered, Comp.imports, Comp.route]
  rw [orderedMerge, orderedMerge, orderedSplit c]
  exact Prod.ext (passMerge _) (passMerge _)

theorem Placed.before {x : Fragment pre (some h) ⟨[], []⟩} {y : Fragment h post K}
    (p : Placed (x.before y) code pc stop i) :
    ∃ mid, Placed x code pc mid ⟨⟩ ∧ Placed y code mid stop i := by
  obtain ⟨mid, _, q⟩ := Placed.seq p
  unfold Comp.emptyLeft at q
  rw [parallelImports, passSplit] at q
  exact ⟨mid, q⟩

section

variable {x : Fragment pre (some (h+1)) ⟨[],[]⟩}

theorem Fragment.stop_peak (x : Fragment pre (some (h+1)) ⟨[],[]⟩) :
    (x.before .stop).maxStack = (x.before .jumpDyn).maxStack :=
  (Fragment.seq_cost x .emptyLeft .stop).2.trans
    (Fragment.seq_cost x .emptyLeft .jumpDyn).2.symm

private theorem prefixFetch (initial rest : List Opcode) {j : Nat} {o : Opcode}
    (get : nth? (initial ++ [.stop]) j = some o) (ne : o ≠ .stop) :
    nth? (initial ++ rest) j = some o ∧
      offset (initial ++ rest) j = offset (initial ++ [.stop]) j := by
  cases Nat.lt_or_ge j initial.length with
  | inl lt =>
    have first := earlier initial [.stop] j lt
    have next := earlier initial rest j lt
    exact ⟨next.1.trans (first.1.symm.trans get), next.2.trans first.2.symm⟩
  | inr le =>
    obtain ⟨k, rfl⟩ := Nat.le.dest le
    rw [(later initial [.stop] k).1] at get
    cases k with
    | zero => exact False.elim (ne (Option.some.inj get.symm))
    | succ k => cases get

/-- Isolate a subroutine's direct prefix for the stack-bound argument.
At its return instruction the shorter program halts. Every other fetch
and every jump destination in it still refers to the same instruction. -/
theorem Placed.stopInstead (p : Placed (x.before .jumpDyn) code pc stop ⟨⟩) :
    ∃ sandbox mid, Placed (x.before .stop) sandbox pc stop ⟨⟩ ∧
      Placed x sandbox pc mid ⟨⟩ ∧ Placed (.jumpDyn (h := h)) code mid stop ⟨⟩ ∧
      (∀ {j o}, nth? sandbox j = some o → o ≠ .stop → nth? code j = some o) ∧
      ∀ {a k}, jumpTarget sandbox a = some k → jumpTarget code a = some k := by
  have peak := p.peak
  obtain ⟨mid,placed,endPC⟩ := p.before
  obtain ⟨_,before,out,tail,eq,first,last,em⟩ := placed
  have jump := (endPC.op (peak := h+1) (o := .jump) rfl).2.1
  have same := Emitter.append_tail (layout x (offset code pc)).emitter ⟨⟩ tail
  cases e : (layout x (offset code pc)).emitter.emit ⟨⟩ [] with
  | none => rw [e] at same; cases em.symm.trans same
  | some ys =>
    rw [e] at same
    have pieces : out = ys ++ tail := Option.some.inj (em.symm.trans same)
    have orig : code = (before ++ ys) ++ tail := by rw [appendAssoc,← pieces,← eq]
    have pos : mid = (before ++ ys).length :=
      suffixLength tail.length (last.trans (by rw [orig,appendedLength]))
    let sandbox := (before ++ ys) ++ [.stop]
    have addr : offset sandbox pc = offset code pc := by
      have front : sandbox = before ++ (ys ++ [.stop]) := appendAssoc _ _ _
      rw [front, first, boundary,eq,boundary]
    have core : (layout x (offset sandbox pc)).emit ⟨⟩ [.stop] = some (ys ++ [.stop]) := by
      rw [addr,Plan.emit,Emitter.append_tail,e]
      rfl
    have body : Placed (x.before .stop) sandbox pc stop ⟨⟩ := by
      rw [← Fragment.stop_peak,(estimates _ (offset sandbox pc)).2] at peak
      refine ⟨peak,before,ys ++ [.stop],[],appendAssoc _ _ _,first,?_,?_⟩
      · dsimp only [sandbox]
        rw [appendedLength,← pos, jump]
        rfl
      · rw [Fragment.before,layout_seq,emit_combine]
        exact core
    obtain ⟨lastPC,front,final⟩ := body.before
    cases Nat.succ.inj ((final.op .stop).2.1.symm.trans jump)
    refine ⟨sandbox,mid,body,front,endPC,?_,?_⟩
    · intro j o found ne
      rw [orig]
      exact (prefixFetch _ _ found ne).1
    · intro a k target
      obtain ⟨off,found⟩ := jumpTarget_spec target
      obtain ⟨actual,b⟩ := prefixFetch _ tail found (fun ne => nomatch ne)
      rw [orig,jumpTarget,← off,← b,indexAt_offset _ _ _ actual]
      exact if_pos actual

end

theorem Placed.next {x : Fragment pre (some h) K} {y : Fragment h post ⟨[], []⟩}
    (p : Placed (x.next y) code pc stop i) :
    ∃ mid, Placed x code pc mid i ∧ Placed y code mid stop ⟨⟩ := by
  obtain ⟨mid, _, q⟩ := Placed.seq p
  unfold Comp.emptyRight Comp.emptyLeft at q
  rw [Comp.importsFlip, parallelImports, passSplit] at q
  exact ⟨mid, q⟩

/-- Two fall-through pieces with no exports route their imports through the cover. -/
theorem Placed.parallel {x : Fragment pre (some h) ⟨[], I⟩} {y : Fragment h post ⟨[], J⟩}
    {c : Cover I J T} {i : Addresses T}
    (p : Placed (x.seq (K := ⟨[], T⟩) (.parallel .nil c) y) code pc stop i) :
    ∃ mid, Placed x code pc mid (c.split i).1 ∧ Placed y code mid stop (c.split i).2 := by
  obtain ⟨mid, _, q⟩ := Placed.seq p
  rw [parallelImports] at q
  exact ⟨mid, q⟩

private theorem labelExports (ys : Addresses I) :
    (Comp.label (h := h) (A := ⟨I, J⟩)).exports (a, ⟨⟩) ys = (a, ys) := by
  dsimp only [Comp.label, Comp.parallel, Comp.ordered, Binds.pass, Binds.ordered,
    Comp.exports, Comp.route]
  rw [orderedMerge, orderedSplit, orderedSplit, Sep.splitFlip, passSplit,
    Sep.splitFlip, passSplit]
  exact congrArg (a, ·) ((Split.mergeFlip (Split.allRight I) ⟨⟩ ys).symm.trans (passMerge ys))

theorem Placed.dest {mid : Nat}
    (p : Placed (.jumpdest (h := h)) code pc mid ⟨⟩) :
    jumpTarget code (offset code pc) = some pc ∧ nth? code pc = some .jumpdest ∧
    mid = pc + 1 ∧ offset code (pc + 1) = offset code pc + 1 := by
  have q := p.localCode [.jumpdest] (fun _ => rfl)
  have d : nth? code pc = some .jumpdest := q.1 0 _ rfl
  refine ⟨?_, d, q.2, ?_⟩
  · rw [jumpTarget, indexAt_offset code pc .jumpdest d]
    exact if_pos d
  · obtain ⟨_, before, out, tail, eq, start, _, em⟩ := p
    have e : .jumpdest :: tail = out := Option.some.inj em
    rw [eq, start, ← e, (later before _ 1).2, boundary, offset_cons_succ, offset_zero]
    rfl

/-- The label immediately precedes the body and passes all imports to it. -/
theorem Placed.label {body : Fragment h post Y} {i : Addresses Y.imp}
    (p : Placed (.seq .jumpdest .label body) code pc stop i) :
    jumpTarget code (offset code pc) = some pc ∧ nth? code pc = some .jumpdest ∧
      Placed body code (pc + 1) stop i := by
  obtain ⟨mid, _, q⟩ := p.seq
  unfold Comp.label at q
  rw [parallelImports, passSplit] at q
  obtain ⟨target, d, rfl, _⟩ := q.1.dest
  exact ⟨target, d, q.2⟩

private theorem backImports (i : Addresses I) :
    (Comp.backward (h := h) (E := [])).imports (a, ⟨⟩) ⟨⟩ i = (⟨⟩, a, i) := by
  dsimp only [Comp.backward, Comp.ordered, Binds.pass, Binds.ordered, Comp.imports, Comp.route]
  rw [orderedMerge, orderedMerge, orderedSplit (Cover.allRight I), passSplit]
  exact Prod.ext rfl (congrArg (a, ·) (passMerge i))

/-- The first import of the body resolves to its own entry JUMPDEST.
Every other import keeps its caller address, including equal-height exits. -/
theorem Placed.backLink {body : Fragment h post ⟨[], h :: I⟩} {i : Addresses I}
    (p : Placed (.seq .jumpdest .backward body) code pc stop i) :
    ∃ a, jumpTarget code a = some pc ∧ nth? code pc = some .jumpdest ∧
      Placed body code (pc + 1) stop (a, i) := by
  obtain ⟨mid, _, q⟩ := p.seq
  have e : (Fragment.jumpdest (h := h)).exportsAt code pc = (offset code pc, ⟨⟩) := rfl
  cases eb : body.exportsAt code mid
  rw [e, eb, backImports] at q
  obtain ⟨target, d, rfl, _⟩ := q.1.dest
  exact ⟨offset code pc, target, d, q.2⟩

/-- The exact opcode index at which the right block is entered, the valid
byte address denoting it, and both placements under the resolved imports. -/
theorem Placed.block {x : Fragment pre none X} {y : Fragment h post Y}
    {b : Comp X ⟨h :: Y.exp, Y.imp⟩ K} (p : Placed (x.block b y) code pc stop i) :
    ∃ mid,
      let addr := offset code mid
      let inputs := b.imports (x.exportsAt code pc) (addr, y.exportsAt code (mid + 1)) i
      jumpTarget code addr = some mid ∧ nth? code mid = some .jumpdest ∧
      (x.block b y).exportsAt code pc =
        b.exports (x.exportsAt code pc) (addr, y.exportsAt code (mid + 1)) ∧
      Placed x code pc mid inputs.1 ∧ Placed y code (mid + 1) stop inputs.2 := by
  let entry : Fragment h post ⟨h :: Y.exp, Y.imp⟩ := .seq .jumpdest .label y
  obtain ⟨mid, exports, px, pq⟩ := p.divide x b entry (layout_block _ _ _ _)
  obtain ⟨body, _, q⟩ := Placed.seq pq
  unfold Comp.label at q
  rw [parallelImports, passSplit] at q
  obtain ⟨pd, py⟩ := q
  obtain ⟨addr, dest, rfl, off⟩ := pd.dest
  have e : entry.exportsAt code mid = (offset code mid, y.exportsAt code (mid + 1)) := by
    unfold Fragment.exportsAt
    unfold entry
    rw [off, layout_seq]
    exact labelExports (a := offset code mid) (J := Y.imp) (h := h) _
  rw [e] at exports px py
  exact ⟨mid, addr, dest, exports, px, py⟩

private theorem linkImports {s : Split R [h] I} {c : Cover R J T}
    (i : Addresses T) :
    (Comp.link (E := []) s c).imports ⟨⟩ (a, ⟨⟩) i =
      (s.merge (c.split i).1 (a, ⟨⟩), (c.split i).2) := by
  dsimp only [Comp.link, Comp.ordered, Binds.pass, Binds.ordered, Comp.imports, Comp.route]
  rw [orderedMerge, orderedMerge, orderedSplit c]
  exact Prod.ext rfl (passMerge _)

/-- Bind the selected reference to the inserted JUMPDEST. The residual
imports are exactly those assigned by the caller's cover. -/
theorem Placed.link {x : Fragment pre none ⟨[], I⟩} {y : Fragment h post ⟨[], J⟩}
    {s : Split R [h] I} {c : Cover R J T} {i : Addresses T}
    (p : Placed (x.block (.link s c) y) code pc stop i) :
    ∃ mid a, jumpTarget code a = some mid ∧ nth? code mid = some .jumpdest ∧
      Placed x code pc mid (s.merge (c.split i).1 (a, ⟨⟩)) ∧
      Placed y code (mid + 1) stop (c.split i).2 := by
  obtain ⟨mid, addr, dest, _, q⟩ := p.block
  cases ex : x.exportsAt code pc
  cases ey : y.exportsAt code (mid + 1)
  rw [ex, ey, linkImports] at q
  exact ⟨mid, offset code mid, addr, dest, q⟩

/-- A link whose last path falls through directly to the bound entry. -/
theorem Placed.seqLink {x : Fragment pre (some h) ⟨[], I⟩} {y : Fragment h post ⟨[], J⟩}
    {s : Split R [h] I} {c : Cover R J T} {i : Addresses T}
    (p : Placed (x.seq (.link s c) (.seq .jumpdest .label y)) code pc stop i) :
    ∃ mid a, jumpTarget code a = some mid ∧ nth? code mid = some .jumpdest ∧
      Placed x code pc mid (s.merge (c.split i).1 (a, ⟨⟩)) ∧
      Placed y code (mid + 1) stop (c.split i).2 := by
  obtain ⟨mid, _, px, pq⟩ := p.seq
  have e : (Fragment.seq .jumpdest .label y).exportsAt code mid = (offset code mid, ⟨⟩) := by
    unfold Fragment.exportsAt
    rw [layout_seq]
    exact labelExports (a := offset code mid) (J := J) (h := h) _
  cases ex : x.exportsAt code pc
  rw [ex, e, linkImports] at px pq
  obtain ⟨body, _, q⟩ := pq.seq
  unfold Comp.label at q
  rw [parallelImports, passSplit] at q
  obtain ⟨pd, py⟩ := q
  obtain ⟨addr, dest, rfl, _⟩ := pd.dest
  exact ⟨mid, offset code mid, addr, dest, px, py⟩

/-- Link the sole jump reference and pass all caller imports to the handler. -/
theorem Placed.forward {x : Fragment pre none ⟨[], [h]⟩}
    {y : Fragment h post ⟨[], I⟩} {i : Addresses I}
    (p : Placed (x.block .forward y) code pc stop i) :
    ∃ mid a, jumpTarget code a = some mid ∧ nth? code mid = some .jumpdest ∧
      Placed x code pc mid (a, ⟨⟩) ∧ Placed y code (mid + 1) stop i := by
  obtain ⟨mid, addr, target, d, px, py⟩ := Placed.link p
  rw [passSplit] at px py
  exact ⟨mid, addr, target, d, px, py⟩

/-- A byte address resolves to an entry whose machine states satisfy `Inv`
at exactly the height carried by the label. The invariant may describe a
continuation's behavior in the ambient program. -/
def Entry (code : List Opcode) (Inv : Machine → Prop) (height addr : Nat) : Prop :=
  ∃ k, jumpTarget code addr = some k ∧ height ≤ 1024 ∧
    ∀ m : Machine, m.pc = k → m.stack.length = height → Inv m

/-- Use the export equality from `Placed.seq` or `Placed.block`. Supplying
the same entry contract at the children and caller proves it at every
public export and at the exact import vectors used by the child placements.
The contract can depend on the program counter, so it may distinguish two
blocks expecting the same stack height. -/
theorem Entry.route {b : Comp X Y K} {l : Addresses X.exp} {r : Addresses Y.exp}
    {e : Addresses K.exp} {i : Addresses K.imp} {Inv : Machine → Prop}
    (exports : e = b.exports l r)
    (left : AllHolds (Entry code Inv) l) (right : AllHolds (Entry code Inv) r)
    (caller : AllHolds (Entry code Inv) i) :
    AllHolds (Entry code Inv) e ∧
    AllHolds (Entry code Inv) (b.imports l r i).1 ∧
    AllHolds (Entry code Inv) (b.imports l r i).2 := by
  rw [exports]
  exact ⟨b.exports_ok _ l r left right, b.imports_ok _ l r i left right caller⟩

end Sonatina.Typed
