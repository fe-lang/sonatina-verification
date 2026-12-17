import Backend.Evm.Lower
import SonatinaExamples.Storage.Source

/-!
# From owned words to EVM storage

The resource machine stops on unowned requests. A successful instruction
uses the same normalized key on the heap and in EVM storage. The compiler
preserves the raw contents of all locations outside the sent heap, even
those outside the caller's frame.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Storage

open Prelude Sonatina.Binding Sonatina.Sequent Sonatina.Typed

/-- Equality as words only at represented slots. Unrepresented slots
may initially have arbitrary values. -/
def Refines (s : Mem) (st : Nat → Nat) : Prop :=
  ∀ a v, s a = some v → wrap256 (st a) = wrap256 v

/-- These requests may read and write the owned slots. No request emits a log. -/
def permits (owned : Nat → Prop) : Access → Prop
  | .sload q | .sstore q => owned q
  | .log => False

def runtime : Lower.Runtime L Mem Unit where
  machine := machine
  Reverts _ := False
  Refines := Refines
  Change s t a b := ∀ slot, s slot = none → t slot = none ∧ b slot = a slot
  Allowed s := permits fun q => s q ≠ none
  allowedMono change access owned := by
    cases access with
    | sload q | sstore q => exact fun free => owned (change q free).1
    | log => exact owned
  refl _ h := ⟨h, rfl⟩
  trans ab bc slot h :=
    let x := ab slot h
    let y := bc slot x.1
    ⟨y.1, y.2.trans x.2⟩

theorem permitsFrame {sent frame whole : Mem} (σ : PRSA.Sep sent frame whole)
    (access : Access) (owns : runtime.Allowed sent access) :
    permits (fun q => sent q ≠ none ∧ frame q = none) access := by
  cases access with
  | sload q | sstore q => exact ⟨owns, PMap.frameFree (σ q) owns⟩
  | log => exact owns

def framing : Lower.Framing runtime (fun _ => Unit) where
  revertsSafe _ bad := bad.elim
  locality := machineLocal
  Untouched s slot := s slot = none
  restrict := by
    intro s f t st split whole slot v own
    have free := PMap.frameFree (split slot) (fun empty => nomatch own.symm.trans empty)
    exact whole slot v ((Heap.frameCell (PRSA.comm split) free).trans own)
  preserves h slot free := (h slot free).2
  rejoin := by
    intro s s' f t t' st st' split split' whole sent' changed slot v own
    cases hf : f slot with
    | none =>
      exact sent' slot v ((Heap.frameCell (PRSA.comm split') hf).symm.trans own)
    | some _ =>
      have free := PMap.frameFree ((PRSA.comm split) slot) (fun e => nomatch hf.symm.trans e)
      have kept := changed slot free
      have same := Heap.keptCell split split' free kept.1
      exact (congrArg wrap256 kept.2).trans (whole slot v (same.symm.trans own))

private theorem pushWord {h : Nat} {s : List Nat} {cd : CallData} (n : Nat) (hs : s.length = h) :
    Runs (.push (h := h) ⟨31, by decide⟩ n) cd s (wrap256 n :: s) 3 := by
  have same : n % 256 ^ (31 + 1) = wrap256 n :=
    congrArg (n % ·) (show 256 ^ (31 + 1) = wordMod from rfl)
  rw [← same]
  intro _ _ _ st p
  exact Runs.push ⟨31, by decide⟩ n hs st p

/-- Zero and one use compact encodings. Other constants use a full word.
No input slot is allocated for unit. -/
private def constant : (n h : Nat) → Lower.PureCode (L := L) ops (Sym.constant n) h
  | 0, _ => ⟨.unit, .push0, 2, fun _ _ _ hs => Runs.push0 hs⟩
  | 1, _ => ⟨.unit, .push ⟨0, by decide⟩ 1, 3, fun cd _ s hs => by
      change Runs _ cd s (1 :: s) 3
      exact Runs.push ⟨0, by decide⟩ 1 hs⟩
  | n+2, _ => ⟨.unit, .push ⟨31, by decide⟩ (n+2), 3,
      fun _ _ _ hs => pushWord (n+2) hs⟩

def compilePure : Lower.PureCompiler (L := L) ops
  | _, _, .constant n, h => some (constant n h)

private def load (h : Nat) : Lower.EffectCode runtime Req.load h :=
  ⟨.word, .returning .word .sload 2100 (by
    intro x sent y sent' st step ref
    change machine (⟨Req.load, x⟩, sent) = .inr (y, sent') at step
    rw [loadStep] at step
    cases own : sent (wrap256 x) with
    | none => rw [own] at step; cases step
    | some v =>
      rw [own] at step
      cases step
      refine ⟨st, ref, runtime.refl, ?_⟩
      intro cd s hs
      change RunsWith _ cd (runtime.Allowed sent) (x :: s) (World.entry st) (wrap256 v :: s) (World.entry st) 2100
      rw [← ref _ _ own]
      exact RunsWith.sload hs (World.entry st) (fun bad => nomatch own.symm.trans bad))
    (fun _ _ _ _ no => no.elim)⟩

theorem storeRefines {sent : Mem} {st : Nat → Nat} (ref : Refines sent st) (key v : Nat) :
    Refines (sent.set (wrap256 key) (wrap256 v)) (Machine.store st key v) := by
  intro slot word own
  by_cases hit : slot = wrap256 key
  · subst slot
    rw [PMap.set_same] at own
    cases own
    rw [Machine.store_same]
  · rw [PMap.set_other _ hit] at own
    rw [Machine.store_other _ hit]
    exact ref slot word own

private def store (h : Nat) : Lower.EffectCode runtime Req.store h :=
  ⟨.pair .word .word, .returning .unit .sstore 22100 (by
    rintro ⟨key, v⟩ sent y sent' st step ref
    change machine (⟨Req.store, (key, v)⟩, sent) = .inr (y, sent') at step
    rw [storeStep] at step
    cases own : sent (wrap256 key) with
    | none => rw [own] at step; cases step
    | some _ =>
      rw [own] at step
      cases step
      refine ⟨Machine.store st key v, storeRefines ref key v, ?_,
        fun _ _ hs => RunsWith.sstore hs (World.entry st) (fun bad => nomatch own.symm.trans bad)⟩
      intro slot free
      have ne : slot ≠ wrap256 key := fun e => by subst slot; exact nomatch free.symm.trans own
      exact ⟨(PMap.set_other sent ne _).trans free, Machine.store_other st ne v⟩)
    (fun _ _ _ _ no => no.elim)⟩

def compileEffect : Lower.EffectCompiler runtime
  | _, _, .load, h => some (load h)
  | _, _, .store, h => some (store h)

/-! ## Calldata at offsets 0, 32 and 64 -/

private def empty : {Γ : Ctx Unit} → Thin Γ [] → Lower.Input Γ
  | _, .nil => ⟨fun _ => ⟨⟩, .skip, 0, by
      intro _ _ _ _ _ p
      cases p.skip
      exact .refl _⟩

/-- Build the tail first. Keeping this position loads its word on top
of the suffix. Skipping the position emits no instructions. -/
private def slot {Ω : Ctx Unit} (offset : Fin 256)
    (next : ∀ {Γ : Ctx Unit}, Thin Γ Ω → Lower.Input Γ) :
    {Γ : Ctx Unit} → Thin Γ (T :: Ω) → Lower.Input Γ
  | _, .skip t => next t
  | _, .keep t =>
    let rest := next t
    let push := if offset.val = 0 then Fragment.push0 else Fragment.push ⟨0, by decide⟩ offset.val
    ⟨fun cd => (wrap256 (cd.word offset.val), rest.read cd),
      rest.code.before (push.before .calldataload),
      rest.gas + ((if offset.val = 0 then 2 else 3) + 3), fun cd => by
        have hs := words_length (All.map Lower.pack (rest.read cd))
        apply Runs.then (rest.sound cd)
        have start : Runs push cd (Lower.stack (rest.read cd))
            (offset.val :: Lower.stack (rest.read cd)) (if offset.val = 0 then 2 else 3) := by
          unfold push
          by_cases eq : offset.val = 0
          · rw [if_pos eq, if_pos eq, eq]
            exact Runs.push0 hs
          · rw [if_neg eq, if_neg eq]
            have fits : offset.val < 256 ^ (0+1) := offset.isLt
            intro st placed
            have reached := Runs.push (cd := cd) ⟨0, by decide⟩ offset.val hs st placed
            rw [immediate_exact (w := ⟨0, by decide⟩) fits] at reached
            exact reached
        intro _ _ _ st p
        exact Runs.then start (Runs.calldataload hs) st p⟩

/-- Compile exactly the calldata positions retained by the term. -/
def loader (d : Term) : Lower.Input d.supp :=
  slot ⟨0, by decide⟩ (slot ⟨32, by decide⟩ (slot ⟨64, by decide⟩ empty)) d.thin

theorem loader_read (d : Term) (cd : CallData) :
    (loader d).read cd = d.thin.select (inputs cd) := by
  cases d with
  | mk _ t _ =>
    cases t <;> rename_i t <;> cases t <;> rename_i t <;> cases t <;> rename_i t <;> cases t <;> rfl

/-- Tie the selected operands to their original calldata positions. -/
def lowerWith (width : Fin 32) (d : Term) : Option (Lower.AcyclicProgram runtime (eval d)) :=
  let input : Lower.Input d.supp := {
    read := fun cd => d.thin.select (inputs cd)
    code := (loader d).code
    gas := (loader d).gas
    sound := fun cd => by rw [← loader_read]; exact (loader d).sound cd }
  Lower.compileState compilePure compileEffect width input d.term.val d.term.property

def lower (d : Term) := lowerWith ⟨0, by decide⟩ d

theorem execute {d : Term} {p} {code} (_ok : lower d = some p)
    (asm : assemble p.fragment = some code) (cd : CallData) {sent frame whole sent' : Mem}
    (σ : PRSA.Sep sent frame whole) (st : Nat → Nat) (ref : Refines whole st)
    {z : ExitVal V [T]} (run : machine.run (eval d cd) sent = .inr (z, sent')) :
    ∃ g st' whole', g ≤ p.gas ∧
      Machine.EndsIn cd code (runtime.Allowed sent) ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (ExitVal.get z)) st' []) ∧
      Refines sent' st' ∧ Refines whole' st' ∧
      (∀ q, sent q = none → st' q = st q) ∧
      machine.run (eval d cd) whole = .inr (z, whole') := by
  obtain ⟨g, dst, after, le, ends, part, full, kept, big, _⟩ :=
    p.framed framing asm cd σ st ref run
  exact ⟨g, dst, after, le, ends, part, full, kept, big⟩

end Sonatina.Examples.Storage
