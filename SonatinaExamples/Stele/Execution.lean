import SonatinaExamples.Stele.Dispatch

/-! # Runtime ABI theorem for the shared procedure

Execution is confined by the selected method. This constrains every
intermediate access, including those on paths that stop with a revert. -/

set_option autoImplicit false
namespace SonatinaExamples.Stele.Reuse
open Sonatina Sonatina.Sequent _root_.Frontend.Stele
open Sonatina.Typed.Lower (callFields)

def allowed (cd : CallData) : Access → Prop
  | .sstore k => readBE 4 cd.bytes = gId ∧ k = 0
  | .sload _ | .log | .tload _ | .tstore _ | .selfbalance | .external _ | .query => False

def state (cd : CallData) (w : World) : State :=
  { entry cd w with aux.procedures := entries, writes := fun i => decide (readBE 4 cd.bytes = gId ∧ i = 0) }

theorem permission (cd : CallData) (w : World) :
    sel (state cd w) = gId → (state cd w).writes 0 = true :=
  fun h => decide_eq_true ⟨(ABI.pick cd).symm.trans h,rfl⟩

def observe (w : World) : Relational.Out State Unit (ExitVal V ABIExits) → Outcome
  | .inl _ => .reverted []
  | .inr (z,t) => .returned (encodeABI z) t.store w.logs w.transient w.snapshot

private theorem execute (a : Driver.Artifact compiler.target) (src : a.source = main)
    (cd : CallData) (w : World) :
    ∃ g, Backend.Within a.metrics.gas g ∧ Machine.EndsIn cd a.code (allowed cd) ⟨0,[],w⟩ g
      (observe w (expected (state cd w))) := by
  let s := state cd w
  have v : CV (Receipt (expected s)) a.source ⟨⟩ s :=
    src.symm ▸ verify s rfl (permission cd w)
  have incl : ∀ a, permits s a → allowed cd a := by
    intro q h
    cases q with
    | sload => cases h
    | sstore i => exact of_decide_eq_true (p := readBE 4 cd.bytes = gId ∧ i = 0) h
    | log | tload | tstore | selfbalance | external | query => cases h
  obtain ⟨⟨p,code,bound⟩⟩ := compiler.certify a
  change p.bound = a.metrics.gas at bound
  rw [← code,← bound]
  have run := p.ofTotal cd (w := w) ⟨rfl,rfl,rfl,rfl,(fun h => Bool.noConfusion h),rfl⟩ v (fun _ _ => ⟨[],rfl⟩)
  change ∃ g, _ ∧ Machine.EndsIn _ _ _ _ g (observe w (expected s))
  rcases run with ⟨e | ⟨z,t⟩,_,receipt,done⟩
  · obtain ⟨data,clean,g,le,ends⟩ := done
    cases clean
    rw [receipt.down]
    exact ⟨g,le,ends.mono incl⟩
  · obtain ⟨g,dst,le,ends,ref,ch⟩ := done
    change Machine.EndsIn _ _ _ _ _ (.returned _ dst.storage dst.logs dst.transient dst.snapshot) at ends
    rw [ch.2.2.2.2.2.2.2 rfl,← ref.2.1] at ends
    rw [receipt.down]
    exact ⟨g,le,ends.mono incl⟩

def answer (cd : CallData) (w : World) : Outcome :=
  let v := 2 * cd.word 4 + 1
  if (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ wrap256 cd.callvalue = 0 ∧ v < wordMod then
    if readBE 4 cd.bytes = fId then .returned (beBytes 32 v) w.storage w.logs w.transient w.snapshot
    else if readBE 4 cd.bytes = gId then
      .returned [] (if w.present cd then Machine.store w.storage 0 v else w.storage) w.logs w.transient w.snapshot
    else .reverted []
  else .reverted []

private theorem affineABI (cd : CallData) (w : World) :
    invokeF ((callFields cd).calldataload 4) (state cd w) =
      if wrap256 cd.callvalue = 0 then
        if 2 * cd.word 4 + 1 < wordMod then .inr (2 * cd.word 4 + 1,state cd w)
        else .inl ()
      else .inl () := by
  unfold invokeF
  have arg : (callFields cd).calldataload 4 = cd.word 4 :=
    wrap256_of_lt (readBE_lt 32 _)
  change (if wrap256 (callFields cd).callvalue = 0 then _ else _) = _
  rw [ABI.value,ABI.arg,arg]
  by_cases h : cd.word 4 < 2^255
  · rw [if_pos h,if_pos ((affineFits _).mpr h),correct _ h]
  · rw [if_neg h,if_neg (fun ok => h ((affineFits _).mp ok))]

theorem expectedABI (cd : CallData) (w : World) (h : cd.size < wordMod) :
    observe w (expected (state cd w)) = answer cd w := by
  have he : sel (state cd w) = readBE 4 cd.bytes := ABI.pick cd
  have len : wrap256 (state cd w).fields.calldatasize = cd.size := ABI.size cd h
  have inv : invokeF ((state cd w).fields.calldataload 4) (state cd w) = _ := affineABI cd w
  unfold expected valid answer
  dsimp only
  rw [he,len,inv]
  by_cases size : (36 ≤ cd.size ∧ cd.size < 2^255 + 4)
  · rw [if_neg (show ¬ cd.size < 4 from Nat.not_lt_of_ge (Nat.le_trans (by decide) size.1)), if_pos size]
    by_cases val : wrap256 cd.callvalue = 0
    · rw [if_pos val]
      by_cases fits : 2 * cd.word 4 + 1 < wordMod
      · rw [if_pos fits,if_pos (And.intro size (And.intro val fits))]
        by_cases f : readBE 4 cd.bytes = fId
        · rw [if_pos f,if_pos f,resume,if_pos f]; rfl
        · rw [if_neg f,if_neg f]
          by_cases g : readBE 4 cd.bytes = gId
          · rw [if_pos g,if_pos g,resume,if_neg f]; rfl
          · rw [if_neg g,if_neg g]; rfl
      · rw [if_neg fits,if_neg (fun (ok : (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ wrap256 cd.callvalue = 0 ∧ 2 * cd.word 4 + 1 < wordMod) => fits ok.2.2)]
        split <;> first | rfl | split <;> rfl
    · rw [if_neg val,if_neg (fun (ok : (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ wrap256 cd.callvalue = 0 ∧ 2 * cd.word 4 + 1 < wordMod) => val ok.2.1)]
      split <;> first | rfl | split <;> rfl
  · rw [if_neg size,if_neg (fun (ok : (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ wrap256 cd.callvalue = 0 ∧ 2 * cd.word 4 + 1 < wordMod) => size ok.1)]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl

/-- Both selectors execute one assembled dispatcher with one callee.
An oversized result, payment, wrong size or unknown method reverts. -/
theorem runABI (cd : CallData) (w : World) (h : cd.size < wordMod) :
    ∃ g, Machine.EndsIn cd artifact.val.code (allowed cd) ⟨0,[],w⟩ g (answer cd w) := by
  rw [← expectedABI cd w h]
  obtain ⟨g,_,go⟩ := execute _ artifact.property cd w
  exact ⟨g,go⟩

/-- The public arithmetic entry never requests storage or logs, even on failure. -/
theorem readOnly (cd : CallData) (w : World) (h : cd.size < wordMod)
    (f : readBE 4 cd.bytes = fId) :
    ∃ g, Machine.EndsIn cd artifact.val.code (fun _ => False) ⟨0,[],w⟩ g (answer cd w) := by
  obtain ⟨g,done⟩ := runABI cd w h
  refine ⟨g,done.mono ?_⟩
  intro a ha
  cases a with
  | sstore => exact (by decide : fId ≠ gId) (f.symm.trans ha.1)
  | sload | log | tload | tstore | selfbalance | external | query => cases ha

/-- The forwarding entry returns no bytes and changes exactly the designated
slot. The frame follows from confinement of every intermediate access. -/
theorem store (cd : CallData) (w : World) (size : (36 ≤ cd.size ∧ cd.size < 2^255 + 4))
    (method : readBE 4 cd.bytes = gId) (free : wrap256 cd.callvalue = 0)
    (present : w.present cd = true) (fits : 2 * cd.word 4 + 1 < wordMod) :
    ∃ gas st, Machine.EndsIn cd artifact.val.code (allowed cd) ⟨0,[],w⟩ gas
      (.returned [] st w.logs w.transient w.snapshot) ∧ st 0 = 2 * cd.word 4 + 1 ∧
      ∀ q, q ≠ 0 → st q = w.storage q := by
  obtain ⟨g,done⟩ := runABI cd w (Nat.lt_trans size.2 (by decide))
  have out : answer cd w =
      .returned [] (Machine.store w.storage 0 (2 * cd.word 4 + 1)) w.logs w.transient w.snapshot := by
    unfold answer
    dsimp only
    rw [if_pos (And.intro size (And.intro free fits)),method,if_neg (by decide : gId ≠ fId),
      if_pos rfl,if_pos present]
  rw [out] at done
  exact ⟨g,_,done,(Machine.store_same w.storage 0 (2 * cd.word 4 + 1)).trans (wrap256_of_lt fits),
    fun q ne => done.frame.1 (fun _ h => h) q (fun grant => ne grant.2)⟩

end SonatinaExamples.Stele.Reuse
