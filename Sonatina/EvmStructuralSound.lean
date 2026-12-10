import Sonatina.EvmStructural
import Sonatina.EvmPlacement

/-!
# The structural semantics of the EVM agrees with the machine

A run of a typed bytecode in the structural semantics (`evmSemantics`) is a run of the machine
with a program counter (`Machine`) on a program where the listing of the bytecode is placed
(`Placed`).

* `Heap.Total h σ` relates the heap of a state to the storage of the machine: each key has its
  word.
* `chain_adequate`: from an entry at an opcode number that the machine reaches, a response at
  the end of the bytecode is a configuration that the machine reaches, a response at a
  reference is a configuration after the `JUMPDEST` of the label, and an end of the run is the
  end of the run of the machine. The proof is the rule of the link (`Fragment.Sound.link`) at
  each composition of the interfaces, with the opcode numbers as the conditions.
* `closed_adequate`: for a bytecode with no import, placed in a program after a listing, the
  statement has no condition on the references. Each reference of a closed bytecode is the
  label of one of its binders (`Bytecode.references_closed`), and the binder of a placed
  listing is a valid target of a jump (`Placed.binder_target`).
* `listing_adequate`: the statement for the closed typed form of a listing (`Bytecode.closedOf`)
  on the machine code of the listing (`assemble`), with each label at its offset.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

/-! ### The heap of a storage -/

/-- The heap has each key, with the word of the storage. -/
def Heap.Total {K V : Type} (h : Heap K V) (σ : K → V) : Prop := ∀ k, h k = some (σ k)

/-- The heap of a storage. -/
def Heap.total {K V : Type} (σ : K → V) : Heap K V := fun k => some (σ k)

theorem Heap.total_total {K V : Type} (σ : K → V) : Heap.Total (Heap.total σ) σ := fun _ => rfl

/-- A write of the heap of a storage is the heap of the storage with the write. -/
theorem Heap.Total.set {K V : Type} [DecidableEq K] {h : Heap K V} {σ : K → V}
    (hT : Heap.Total h σ) (k : K) (v : V) :
    Heap.Total (PMap.set h k v) (fun j => if j = k then v else σ j) := by
  intro j
  show (if e : j = k then some (e ▸ v) else h j) = some (if j = k then v else σ j)
  by_cases e : j = k
  · subst e
    rw [dif_pos rfl, if_pos rfl]
  · rw [dif_neg e, if_neg e]
    exact hT j

/-- A heap with each key has one storage. -/
theorem Heap.Total.unique {K V : Type} {h : Heap K V} {σ σ' : K → V}
    (hT : Heap.Total h σ) (hT' : Heap.Total h σ') : σ = σ' :=
  funext fun k => Option.some.inj ((hT k).symm.trans (hT' k))

/-! ### The step of an opcode with no program, at an opcode number of a program -/

/-- A step with no program, at the opcode number `pc` and the storage `σ`. -/
def stepAt (pc : Nat) (σ : Nat → Nat) : Step → Step
  | .next m => .next ⟨pc + 1, m.stack, m.memory, σ⟩
  | .returned d _ => .returned d σ
  | .reverted => .reverted

theorem Opcode.kind_load {o : Opcode} (h : o.kind = .load) : o = .sload := by
  cases o <;> first | rfl | cases h

theorem Opcode.kind_store {o : Opcode} (h : o.kind = .store) : o = .sstore := by
  cases o <;> first | rfl | cases h

theorem Opcode.kind_leave {o : Opcode} (h : o.kind = .leave) : o = .jump := by
  cases o <;> first | rfl | cases h

/-- A step of an opcode with no use of the storage, with no program, is its step at each opcode
number of each program and at each storage. -/
theorem exec_other (cd : CallData) (code : List Opcode) (pc : Nat) (st mem : List Nat)
    (σ : Nat → Nat) (o : Opcode) (x : Step) (hk : o.kind = .other)
    (h : Machine.exec cd [] ⟨0, st, mem, fun _ => 0⟩ o = some x) :
    Machine.exec cd code ⟨pc, st, mem, σ⟩ o = some (stepAt pc σ x) := by
  cases o
  case sload => cases hk
  case sstore => cases hk
  case jump => cases hk
  case dup n =>
    change (nth? st n.val).map _ = some x at h
    show (nth? st n.val).map _ = _
    cases hv : nth? st n.val with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; cases h; rfl
  case swap n =>
    change (exchange st n.val).map _ = some x at h
    show (exchange st n.val).map _ = _
    cases hv : exchange st n.val with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; cases h; rfl
  case mstore =>
    rcases st with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases h
    · cases h
    · change (if a = 32 * mem.length then _ else _) = some x at h
      show (if a = 32 * mem.length then _ else _) = _
      by_cases hc : a = 32 * mem.length
      · rw [if_pos hc] at h; rw [if_pos hc]; cases h; rfl
      · rw [if_neg hc] at h; cases h
  case jumpi =>
    rcases st with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases h
    · cases h
    · change (if b = 0 then _ else _) = some x at h
      show (if b = 0 then _ else _) = _
      by_cases hc : b = 0
      · rw [if_pos hc] at h; rw [if_pos hc]; cases h; rfl
      · rw [if_neg hc] at h; cases h
  case ret =>
    rcases st with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases h
    · cases h
    · change (if a = 0 then (if b = 32 * mem.length then _ else _) else _) = some x at h
      show (if a = 0 then (if b = 32 * mem.length then _ else _) else _) = _
      by_cases hc : a = 0
      · rw [if_pos hc] at h; rw [if_pos hc]
        by_cases hc' : b = 32 * mem.length
        · rw [if_pos hc'] at h; rw [if_pos hc']; cases h; rfl
        · rw [if_neg hc'] at h; cases h
      · rw [if_neg hc] at h; cases h
  case revert =>
    rcases st with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases h
    · cases h
    · change (if b = 0 then _ else _) = some x at h
      show (if b = 0 then _ else _) = _
      by_cases hc : b = 0
      · rw [if_pos hc] at h; rw [if_pos hc]; cases h; rfl
      · rw [if_neg hc] at h; cases h
  all_goals
    rcases st with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> first | (cases h; rfl) | cases h

/-- The step of the machine at an opcode with a step. -/
theorem step_of_exec {cd : CallData} {code : List Opcode} {m : Machine} {o : Opcode}
    {x : Step} (ho : nth? code m.pc = some o) (he : m.exec cd code o = some x) :
    m.step cd code = Machine.bounded x := by
  unfold Machine.step
  rw [ho]
  show (m.exec cd code o).bind Machine.bounded = _
  rw [he]
  rfl

/-! ### The conditions of the machine with a program counter -/

section Adequate

variable (cd : CallData) (addr : EvmLabel → Nat) (code : List Opcode) (m₀ : Machine)

/-- The machine goes from `m₀` to the opcode number `pc` with the stack and the memory of the
state and a storage whose heap is the heap of the state, and the stack is in its bound. -/
def AtPc (pc : Nat) (s : EvmState) : Prop :=
  ∃ σ, Heap.Total s.2 σ ∧ Machine.Goes cd code m₀ ⟨pc, s.1.1, s.1.2, σ⟩ ∧ s.1.1.length ≤ 1024

/-- The opcode number after the `JUMPDEST` of a label. -/
def destOf (ℓ : EvmLabel) : Nat :=
  match jumpTarget code (addr ℓ) with
  | some k => k + 1
  | none => 0

/-- The run of the machine from `m₀` has the end of the stop: a revert, or the returned words
with a storage whose heap is the heap of the stop. A state with no step has no condition. -/
def StopOk : EvmStop → Prop
  | .inl .stop => ∃ g, Machine.Ends cd code m₀ g none
  | .inl .fault => True
  | .inr z => ∃ σ g, Heap.Total z.2 σ ∧ Machine.Ends cd code m₀ g (some (z.1, σ))

variable {cd code m₀} in
/-- The end of the run of the machine at a stop with the returned words and a heap, with the
storage of the heap. -/
theorem StopOk.ends {z : List Nat × Heap Nat Nat} {σ : Nat → Nat}
    (h : StopOk cd code m₀ (.inr z)) (hT : Heap.Total z.2 σ) :
    ∃ g, Machine.Ends cd code m₀ g (some (z.1, σ)) := by
  obtain ⟨σ', g, hT', he⟩ := h
  cases hT'.unique hT
  exact ⟨g, he⟩

/-- The address of the label is below `2 ^ 16` and is a valid target of a jump. -/
def HasTarget (ℓ : EvmLabel) : Prop :=
  addr ℓ < 2 ^ 16 ∧ ∃ k, jumpTarget code (addr ℓ) = some k

/-- The condition of the machine at an entry: the opcode number `P` at the start, and the
opcode number after the `JUMPDEST` of the label at a binder. -/
def PreP (P : Nat) {K : Intf EvmLabel} : K.Entry × EvmState → Prop
  | (none, s) => AtPc cd code m₀ P s
  | (some ⟨ℓ, _⟩, s) => AtPc cd code m₀ (destOf addr code ℓ) s

/-- The condition of the machine at a response. -/
def PostP (Q : Nat) {K : Intf EvmLabel} : Response EvmState EvmStop K → Prop
  | .inl e => StopOk cd code m₀ e
  | .inr (none, s) => AtPc cd code m₀ Q s
  | .inr (some ⟨ℓ, _⟩, s) => AtPc cd code m₀ (destOf addr code ℓ) s

/-- The condition of the machine at the response of the run that a search finds from the entry
`a`. A search with no run has no condition.

`FoundP` is irreducible for the elaborator after `runner_adequate`, as `Fragment.Found` is: the
elaborator does not run the search in the type of an instance of the theorem, and the kernel
runs it when it compares this type with the condition of a response (`kernel_exact`). -/
def FoundP (Q : Nat) {K : Intf EvmLabel} {F : Fragment EvmState EvmStop K}
    (a : K.Entry × EvmState) : Option ((r : Response EvmState EvmStop K) × F a r) → Prop
  | none => True
  | some x => PostP cd addr code m₀ Q x.1

/-- The condition of the machine at a state, as a type. -/
abbrev AtPcT (pc : Nat) (s : EvmState) : Type := PLift (AtPc cd code m₀ pc s)

/-- The condition of the machine at a stop, as a type. -/
abbrev StopOkT (e : EvmStop) : Type := PLift (StopOk cd code m₀ e)

/-- A fragment has the conditions of the machine at two opcode numbers. -/
def SoundP (P Q : Nat) {K : Intf EvmLabel} (F : Fragment EvmState EvmStop K) : Prop :=
  ∀ a r, PreP cd addr code m₀ P a → F a r → PostP cd addr code m₀ Q r

variable {cd addr code m₀}

/-- The condition at an entry, as the condition of the rule of the link. -/
def PreP.up {P : Nat} {K : Intf EvmLabel} : (a : K.Entry × EvmState) →
    PreP cd addr code m₀ P a → Fragment.Pre (AtPcT cd code m₀) (destOf addr code) P a
  | (none, _), h => ⟨h⟩
  | (some ⟨_, _⟩, _), h => ⟨h⟩

theorem PreP.down {P : Nat} {K : Intf EvmLabel} : (a : K.Entry × EvmState) →
    Fragment.Pre (AtPcT cd code m₀) (destOf addr code) P a → PreP cd addr code m₀ P a
  | (none, _), h => h.down
  | (some ⟨_, _⟩, _), h => h.down

/-- The condition at a response, as the condition of the rule of the link. -/
def PostP.up {Q : Nat} {K : Intf EvmLabel} : (r : Response EvmState EvmStop K) →
    PostP cd addr code m₀ Q r →
      Fragment.Post (AtPcT cd code m₀) (destOf addr code) (StopOkT cd code m₀) Q r
  | .inl _, h => ⟨h⟩
  | .inr (none, _), h => ⟨h⟩
  | .inr (some ⟨_, _⟩, _), h => ⟨h⟩

theorem PostP.down {Q : Nat} {K : Intf EvmLabel} : (r : Response EvmState EvmStop K) →
    Fragment.Post (AtPcT cd code m₀) (destOf addr code) (StopOkT cd code m₀) Q r →
      PostP cd addr code m₀ Q r
  | .inl _, h => h.down
  | .inr (none, _), h => h.down
  | .inr (some ⟨_, _⟩, _), h => h.down

/-- The conditions of the machine as the evidence of the rule of the link. -/
def SoundP.up {P Q : Nat} {K : Intf EvmLabel} {F : Fragment EvmState EvmStop K}
    (h : SoundP cd addr code m₀ P Q F) :
    Fragment.Sound (AtPcT cd code m₀) (destOf addr code) (StopOkT cd code m₀) P Q F :=
  fun a r pre run => PostP.up r (h a r (PreP.down a pre) run)

theorem SoundP.down {P Q : Nat} {K : Intf EvmLabel} {F : Fragment EvmState EvmStop K}
    (h : Fragment.Sound (AtPcT cd code m₀) (destOf addr code) (StopOkT cd code m₀) P Q F) :
    SoundP cd addr code m₀ P Q F :=
  fun a r pre run => PostP.down r (h a r (PreP.up a pre) run)

/-- The link of two fragments with the conditions of the machine: the rule of the link. -/
theorem SoundP.link {P R Q : Nat} {K₁ K₂ K : Intf EvmLabel} (σ : Comp K₁ K₂ K)
    {F₁ : Fragment EvmState EvmStop K₁} {F₂ : Fragment EvmState EvmStop K₂}
    (h₁ : SoundP cd addr code m₀ P R F₁) (h₂ : SoundP cd addr code m₀ R Q F₂) :
    SoundP cd addr code m₀ P Q (Fragment.link σ F₁ F₂) :=
  SoundP.down (Fragment.Sound.link σ h₁.up h₂.up)

/-! ### The code points -/

variable {K : Intf EvmLabel}

theorem destOf_eq {ℓ : EvmLabel} {k : Nat} (hk : jumpTarget code (addr ℓ) = some k) :
    destOf addr code ℓ = k + 1 := by
  unfold destOf
  rw [hk]

/-- `SLOAD`. -/
theorem load_post {pc : Nat} {s : EvmState} {ℓs : List EvmLabel} (own : K.imp ≡ ℓs)
    (ho : nth? code pc = some .sload) (h : AtPc cd code m₀ pc s) :
    PostP cd addr code m₀ (pc + 1) (K := K)
      (plainResponse addr (evmSemantics cd) ℓs own (EvmState.loadStep s.1.2 s.1.1 s.2)) := by
  obtain ⟨⟨st, mem⟩, hp⟩ := s
  obtain ⟨σ, hT, hg, hlen⟩ := h
  cases st with
  | nil => exact trivial
  | cons k t =>
    show PostP cd addr code m₀ (pc + 1)
      (plainResponse addr (evmSemantics cd) ℓs own
        (afterCall (fun _ : Unit => Halt.fault)
          (fun v : Nat => EvmState.bounded none (v :: t) mem) (Heap.loadOut (hp k) hp)))
    have hcell : hp k = some (σ k) := hT k
    rw [hcell]
    have hb : (σ k :: t).length ≤ 1024 := hlen
    show PostP cd addr code m₀ (pc + 1)
      (plainResponse addr (evmSemantics cd) ℓs own
        (keepResource hp (if (σ k :: t).length ≤ 1024 then
          (.inr (.inr (none, (σ k :: t, mem))) : EvmState.Pure (Option Nat))
          else .inl .fault)))
    rw [if_pos hb]
    exact ⟨σ, hT, hg.trans (Machine.Goes.step ho rfl hb), hb⟩

/-- `SSTORE`. -/
theorem store_post {pc : Nat} {s : EvmState} {ℓs : List EvmLabel} (own : K.imp ≡ ℓs)
    (ho : nth? code pc = some .sstore) (h : AtPc cd code m₀ pc s) :
    PostP cd addr code m₀ (pc + 1) (K := K)
      (plainResponse addr (evmSemantics cd) ℓs own (EvmState.storeStep s.1.2 s.1.1 s.2)) := by
  obtain ⟨⟨st, mem⟩, hp⟩ := s
  obtain ⟨σ, hT, hg, hlen⟩ := h
  rcases st with _ | ⟨k, _ | ⟨v, t⟩⟩
  · exact trivial
  · exact trivial
  · show PostP cd addr code m₀ (pc + 1)
      (plainResponse addr (evmSemantics cd) ℓs own
        (afterCall (fun _ : Unit => Halt.fault)
          (fun _ : PUnit => EvmState.bounded none t mem)
          (Heap.storeOut (hp k) (PMap.set hp k v))))
    have hcell : hp k = some (σ k) := hT k
    rw [hcell]
    have hb : t.length ≤ 1024 := by
      have : (k :: v :: t).length ≤ 1024 := hlen
      simp only [List.length_cons] at this
      omega
    show PostP cd addr code m₀ (pc + 1)
      (plainResponse addr (evmSemantics cd) ℓs own
        (keepResource (PMap.set hp k v) (if t.length ≤ 1024 then
          (.inr (.inr (none, (t, mem))) : EvmState.Pure (Option Nat))
          else .inl .fault)))
    rw [if_pos hb]
    exact ⟨_, hT.set k v, hg.trans (Machine.Goes.step ho rfl hb), hb⟩

/-- A `JUMP` to the address of one of the references. -/
theorem leave_post {pc : Nat} {s : EvmState} {ℓs : List EvmLabel} (own : K.imp ≡ ℓs)
    (ho : nth? code pc = some .jump) (hd : ∀ ℓ, ℓ ∈ ℓs → HasTarget addr code ℓ)
    (h : AtPc cd code m₀ pc s) :
    PostP cd addr code m₀ (pc + 1) (K := K)
      (plainResponse addr (evmSemantics cd) ℓs own
        (keepResource s.2 (EvmState.leaveStep s.1))) := by
  obtain ⟨⟨st, mem⟩, hp⟩ := s
  obtain ⟨σ, hT, hg, hlen⟩ := h
  cases st with
  | nil => exact trivial
  | cons a t =>
    show PostP cd addr code m₀ (pc + 1)
      (leaveTo (evmSemantics cd) ℓs own ((t, mem), hp) (firstAt addr a ℓs))
    cases hf : firstAt addr a ℓs with
    | none => exact trivial
    | some x =>
      obtain ⟨hax, hmem⟩ := firstAt_spec ℓs x hf
      obtain ⟨_, k, hk⟩ := hd x.1 hmem
      show AtPc cd code m₀ (destOf addr code x.1) ((t, mem), hp)
      rw [destOf_eq hk]
      have hlen' : t.length ≤ 1024 := Nat.le_of_succ_le hlen
      rw [hax] at hk
      exact ⟨σ, hT, hg.trans (Machine.goes_jump ho hk hlen'), hlen'⟩

/-- An opcode with no use of the storage. -/
theorem other_post {pc : Nat} {o : Opcode} {s : EvmState} {ℓs : List EvmLabel}
    (own : K.imp ≡ ℓs) (hk : o.kind = .other) (ho : nth? code pc = some o)
    (h : AtPc cd code m₀ pc s) :
    PostP cd addr code m₀ (pc + 1) (K := K)
      (plainResponse addr (evmSemantics cd) ℓs own
        (keepResource s.2 (EvmState.pureStep cd o s.1))) := by
  obtain ⟨⟨st, mem⟩, hp⟩ := s
  obtain ⟨σ, hT, hg, hlen⟩ := h
  unfold EvmState.pureStep
  cases he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o with
  | none => exact trivial
  | some x =>
    have hx : (⟨pc, st, mem, σ⟩ : Machine).exec cd code o = some (stepAt pc σ x) :=
      exec_other cd code pc st mem σ o x hk he
    have hstep := step_of_exec (m := ⟨pc, st, mem, σ⟩) ho hx
    cases x with
    | next m' =>
      by_cases hb : m'.stack.length ≤ 1024
      · have hbd : Machine.bounded (.next m') = some (.next m') := by
          rw [Machine.bounded, if_pos hb]
        show PostP cd addr code m₀ (pc + 1)
          (plainResponse addr (evmSemantics cd) ℓs own (keepResource hp
            (match (Machine.bounded (.next m')) with
              | none => .inl .fault
              | some (.next m) => .inr (.inr (none, (m.stack, m.memory)))
              | some (.returned d _) => .inr (.inl d)
              | some .reverted => .inl .stop)))
        rw [hbd]
        exact ⟨σ, hT, hg.trans (Machine.Goes.step ho hx hb), hb⟩
      · have hbd : Machine.bounded (.next m') = none := by
          rw [Machine.bounded, if_neg hb]
        show PostP cd addr code m₀ (pc + 1)
          (plainResponse addr (evmSemantics cd) ℓs own (keepResource hp
            (match (Machine.bounded (.next m')) with
              | none => .inl .fault
              | some (.next m) => .inr (.inr (none, (m.stack, m.memory)))
              | some (.returned d _) => .inr (.inl d)
              | some .reverted => .inl .stop)))
        rw [hbd]
        exact trivial
    | returned d σ' =>
      obtain ⟨g, hends⟩ := hg.ends ⟨_, .returned hstep⟩
      exact ⟨σ, g, hT, hends⟩
    | reverted => exact hg.ends ⟨_, .reverted hstep⟩

/-- An instruction with no label in its machine code, with the references `ℓs`. -/
theorem plain_post {pc : Nat} {o : Opcode} {s : EvmState} {ℓs : List EvmLabel}
    (own : K.imp ≡ ℓs) (ho : nth? code pc = some o) (hd : ∀ ℓ, ℓ ∈ ℓs → HasTarget addr code ℓ)
    (h : AtPc cd code m₀ pc s) :
    PostP cd addr code m₀ (pc + 1) (K := K)
      (plainResponse addr (evmSemantics cd) ℓs own ((evmSemantics cd).plain o s)) := by
  show PostP cd addr code m₀ (pc + 1)
    (plainResponse addr (evmSemantics cd) ℓs own (EvmState.stepOf cd o o.kind s))
  cases hk : o.kind with
  | load =>
    cases Opcode.kind_load hk
    exact load_post own ho h
  | store =>
    cases Opcode.kind_store hk
    exact store_post own ho h
  | leave =>
    cases Opcode.kind_leave hk
    exact leave_post own ho hd h
  | other => exact other_post own hk ho h

/-- A binder: the run from the code point before it, and the entry at its label. -/
theorem label_post {before f : List (Point evmTarget EvmLabel)} {ℓ : EvmLabel} {s : EvmState}
    (hp : Placed addr code before (.label ℓ :: f))
    (h : AtPc cd code m₀ (pcAfter addr before) s ∨ AtPc cd code m₀ (destOf addr code ℓ) s) :
    AtPc cd code m₀ (pcAfter addr (before ++ [.label ℓ])) s := by
  obtain ⟨_, hk⟩ := hp.label_at
  rw [pcAfter_label]
  rcases h with h | h
  · obtain ⟨σ, hT, hg, hlen⟩ := h
    exact ⟨σ, hT, hg.trans (Machine.goes_jumpdest (jumpTarget_spec hk).2 hlen), hlen⟩
  · rwa [destOf_eq hk] at h

/-- An instruction with a reference. -/
theorem jump_post {before f : List (Point evmTarget EvmLabel)} (j : EvmJump) {ℓ : EvmLabel}
    {s : EvmState} (hp : Placed addr code before (.jump j ℓ :: f)) (hd : HasTarget addr code ℓ)
    (h : AtPc cd code m₀ (pcAfter addr before) s) (e : Elem ℓ K.imp) :
    PostP cd addr code m₀ (pcAfter addr (before ++ [.jump j ℓ]))
      (jumpResponse e ((evmSemantics cd).jump j (addr ℓ) s)) := by
  obtain ⟨⟨st, mem⟩, hh⟩ := s
  obtain ⟨ha, k, hk⟩ := hd
  obtain ⟨σ, hT, hg, hlen⟩ := h
  cases j with
  | goto =>
    show PostP cd addr code m₀ _
      (jumpResponse e (keepResource hh (if st.length + 1 ≤ 1024 then
        (.inr (.inr (true, (st, mem))) : EvmState.Pure Bool) else .inl .fault)))
    by_cases hb : st.length + 1 ≤ 1024
    · rw [if_pos hb]
      show AtPc cd code m₀ (destOf addr code ℓ) ((st, mem), hh)
      rw [destOf_eq hk]
      exact ⟨σ, hT, hg.trans (hp.goes_goto ha hk hb), hlen⟩
    · rw [if_neg hb]
      exact trivial
  | iftrue =>
    rcases st with _ | ⟨flag, st⟩
    · exact trivial
    · show PostP cd addr code m₀ _
        (jumpResponse e (keepResource hh (if st.length + 2 ≤ 1024 then
          (if flag = 0 then (.inr (.inr (false, (st, mem))) : EvmState.Pure Bool)
            else .inr (.inr (true, (st, mem))))
          else .inl .fault)))
      by_cases hb : st.length + 2 ≤ 1024
      · rw [if_pos hb]
        have hst : st.length ≤ 1024 := by omega
        by_cases hflag : flag = 0
        · rw [if_pos hflag]
          subst hflag
          exact ⟨σ, hT, hg.trans (hp.goes_iftrue_skipped ha hb), hst⟩
        · rw [if_neg hflag]
          show AtPc cd code m₀ (destOf addr code ℓ) ((st, mem), hh)
          rw [destOf_eq hk]
          exact ⟨σ, hT, hg.trans (hp.goes_iftrue_taken ha hk hflag hb), hst⟩
      · rw [if_neg hb]
        exact trivial
  | pushLabel =>
    show PostP cd addr code m₀ _
      (jumpResponse e (keepResource hh (if st.length + 1 ≤ 1024 then
        (.inr (.inr (false, (addr ℓ % 256 ^ (1 + 1) :: st, mem))) : EvmState.Pure Bool)
        else .inl .fault)))
    by_cases hb : st.length + 1 ≤ 1024
    · rw [if_pos hb]
      have hmod : addr ℓ % 256 ^ (1 + 1) = addr ℓ :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq ha (by decide))
      rw [hmod]
      exact ⟨σ, hT, hg.trans (hp.goes_pushLabel ha hb), hb⟩
    · rw [if_neg hb]
      exact trivial

/-- The response of a placed code point from an entry with its condition has its condition. -/
theorem point_post {stackOf : EvmLabel → List Entry} {ψ₁ ψ₂ : List Entry}
    (c : Code evmTarget stackOf ψ₁ ψ₂ K) {before f : List (Point evmTarget EvmLabel)}
    (hp : Placed addr code before (c.point :: f))
    (hd : ∀ ℓ, ℓ ∈ references [c.point] → HasTarget addr code ℓ) (a : K.Entry × EvmState)
    (h : PreP cd addr code m₀ (pcAfter addr before) a) :
    PostP cd addr code m₀ (pcAfter addr (before ++ [c.point]))
      (c.response addr (evmSemantics cd) a) := by
  obtain ⟨exp, imp⟩ := K
  obtain ⟨e, s⟩ := a
  cases c with
  | instr i =>
    obtain ⟨px, noExp⟩ := i
    cases noExp
    cases e with
    | some x => exact nomatch x.2
    | none =>
      cases px with
      | plain p hty own =>
        have := plain_post (addr := addr) own hp.plain_at (fun _ h => nomatch h) h
        show PostP cd addr code m₀ (pcAfter addr (before ++ [.plain p])) _
        rw [pcAfter_plain]
        exact this
      | jump j ℓ hty own =>
        exact jump_post j hp (hd ℓ (List.mem_cons_self ..)) h _
      | ret p ℓs hty own =>
        have := plain_post (addr := addr) own hp.ret_at
          (fun ℓ hℓ => hd ℓ (List.mem_append_left _ hℓ)) h
        show PostP cd addr code m₀ (pcAfter addr (before ++ [.ret p ℓs])) _
        rw [pcAfter_ret]
        exact this
  | label ℓ e₁ e₂ ex =>
    obtain ⟨px, noImp⟩ := ex
    cases px
    cases noImp
    cases e with
    | none => exact label_post hp (.inl h)
    | some x =>
      obtain ⟨ℓ', q⟩ := x
      cases singleElem q
      exact label_post hp (.inr h)

/-! ### Bytecode -/

/-- A run of a placed bytecode is a run of the machine: from an entry at an opcode number that
the machine reaches, a response at the end of the bytecode is a configuration that the machine
reaches, a response at a reference is a configuration after the `JUMPDEST` of the label, and a
response with an end is the end of the run of the machine. Each reference of the bytecode has a
valid target of a jump. -/
theorem chain_adequate {stackOf : EvmLabel → List Entry} :
    {ψ₁ ψ₂ : List Entry} → {K : Intf EvmLabel} →
    (b : Bytecode evmTarget stackOf ψ₁ ψ₂ K) →
    (before : List (Point evmTarget EvmLabel)) → Placed addr code before b.listing →
    (∀ ℓ, ℓ ∈ references b.listing → HasTarget addr code ℓ) →
    SoundP cd addr code m₀ (pcAfter addr before) (pcAfter addr (before ++ b.listing))
      (Bytecode.runs addr (evmSemantics cd) b)
  | _, _, _, .nil e, before, _, _ => by
    apply SoundP.down
    refine Fragment.Sound.toEnd _ _ e fun s hs => ?_
    show AtPcT cd code m₀ (pcAfter addr (before ++ [])) s
    rw [List.append_nil]
    exact hs
  | _, _, _, .cons c σ b, before, hp, hd => by
    have hrefs : references (c.point :: Bytecode.listing b) =
        references [c.point] ++ references (Bytecode.listing b) :=
      references_append [c.point] (Bytecode.listing b)
    have h₁ : SoundP cd addr code m₀ (pcAfter addr before) (pcAfter addr (before ++ [c.point]))
        (Code.runs addr (evmSemantics cd) c) := by
      intro a r pre run
      cases run.toEq
      exact point_post c hp
        (fun ℓ hℓ => hd ℓ (by
          show ℓ ∈ references (c.point :: Bytecode.listing b)
          rw [hrefs]
          exact List.mem_append_left _ hℓ)) a pre
    have h₂ := chain_adequate b (before ++ [c.point]) hp.tail
      (fun ℓ hℓ => hd ℓ (by
        show ℓ ∈ references (c.point :: Bytecode.listing b)
        rw [hrefs]
        exact List.mem_append_right _ hℓ))
    have hl : before ++ c.point :: Bytecode.listing b =
        before ++ [c.point] ++ Bytecode.listing b := by
      rw [List.append_assoc]
      rfl
    show SoundP cd addr code m₀ _ (pcAfter addr (before ++ c.point :: Bytecode.listing b)) _
    rw [hl]
    exact SoundP.link σ h₁ h₂

/-- A run of a bytecode with no import from its start, with the listing placed in a program
after the listing `before` and a storage whose heap is the heap of the first state: an end of
the run is the end of the run of the machine from the first opcode of the listing, and a
response at the end of the bytecode is a configuration that the machine reaches. -/
theorem closed_adequate {stackOf : EvmLabel → List Entry} {ψ₁ ψ₂ : List Entry}
    (b : Bytecode evmTarget stackOf ψ₁ ψ₂ K) (closed : K.imp = [])
    (before : List (Point evmTarget EvmLabel)) (hp : Placed addr code before b.listing)
    (s : EvmState) {σ : Nat → Nat}
    (hT : Heap.Total s.2 σ) (hs : s.1.1.length ≤ 1024) (r : Response EvmState EvmStop K)
    (run : Bytecode.runs addr (evmSemantics cd) b (none, s) r) :
    PostP cd addr code ⟨pcAfter addr before, s.1.1, s.1.2, σ⟩
      (pcAfter addr (before ++ b.listing)) r :=
  chain_adequate (cd := cd) (m₀ := ⟨pcAfter addr before, s.1.1, s.1.2, σ⟩) b before hp
    (fun _ hℓ => hp.binder_target (b.references_closed closed hℓ)) (none, s) r
    ⟨σ, hT, Machine.Goes.refl _, hs⟩ run

/-- The response of the run that the search finds, from the start of a bytecode with no import
whose listing is placed at the start of a program, has the condition of the machine. -/
theorem runner_adequate {stackOf : EvmLabel → List Entry} {ψ₁ ψ₂ : List Entry}
    (b : Bytecode evmTarget stackOf ψ₁ ψ₂ K) (closed : K.imp = [])
    (hp : Placed addr code [] b.listing) (s : EvmState) {σ : Nat → Nat}
    (hT : Heap.Total s.2 σ) (hs : s.1.1.length ≤ 1024) (n : Nat) :
    FoundP cd addr code ⟨0, s.1.1, s.1.2, σ⟩ (pcAfter addr b.listing) (none, s)
      (Bytecode.runner addr (evmSemantics cd) n b (none, s)) := by
  cases Bytecode.runner addr (evmSemantics cd) n b (none, s) with
  | none => exact trivial
  | some r => exact closed_adequate b closed [] hp s hT hs r.1 r.2

/-- The response of the run that the search finds on the closed typed form of a listing has the
condition of the machine on the machine code of the listing, with each label at its offset in
the listing. The listing binds no label two times and has at most `2 ^ 16` bytes. -/
theorem listing_adequate {stackOf : EvmLabel → List Entry} {ψ₁ ψ₂ : List Entry}
    {ps : List (Point evmTarget EvmLabel)} {b : Bytecode evmTarget stackOf ψ₁ ψ₂ ⟨[], []⟩}
    (hb : Bytecode.closedOf stackOf ψ₁ ψ₂ ps = some b) (hnodup : (binders ps).Nodup)
    (hsize : listingSize ps ≤ 2 ^ 16) (s : EvmState) {σ : Nat → Nat}
    (hT : Heap.Total s.2 σ) (hs : s.1.1.length ≤ 1024) (n : Nat) :
    FoundP cd (fun ℓ => labelOffset ℓ 0 ps) (assemble ps) ⟨0, s.1.1, s.1.2, σ⟩
      (pcAfter (fun ℓ => labelOffset ℓ 0 ps) ps) (none, s)
      (Bytecode.runner (fun ℓ => labelOffset ℓ 0 ps) (evmSemantics cd) n b (none, s)) := by
  have hl : b.listing = ps := Bytecode.listing_closedOf hb
  have hp : Placed (fun ℓ => labelOffset ℓ 0 ps) (assemble ps) [] b.listing := by
    rw [hl]
    exact placed_listing ps hnodup hsize
  have h := runner_adequate (cd := cd) b rfl hp s hT hs n
  rwa [hl] at h

attribute [irreducible] FoundP

end Adequate

end Sonatina
