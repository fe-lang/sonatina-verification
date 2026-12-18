import SonatinaExamples.Erc20.Compiler
import Backend.Evm.Lower
import Backend.Evm.Driver

/-! # ERC-20 transfer from dispatch to a confined EVM outcome

The mapping at root zero is observed on precisely the two participating
addresses. The caller supplies collision freedom on that pair, and EVM words
in those slots. The rest of the storage function is unrestricted.
-/

set_option autoImplicit false
namespace Sonatina.Examples.Erc20
open Prelude Sequent Binding Typed

/-- Either participating balance is available, including the aliased case. -/
def footprint (cd : CallData) (st : Storage) : Cells := fun k =>
  if k = src cd ∨ k = dst cd then some (st k) else none

theorem fromCell (cd : CallData) (st : Storage) :
    footprint cd st (src cd) = some (st (src cd)) := if_pos (.inl rfl)
theorem toCell (cd : CallData) (st : Storage) :
    footprint cd st (dst cd) = some (st (dst cd)) := if_pos (.inr rfl)

def rights (cd : CallData) : Access → Prop
  | .sload k | .sstore k => k = src cd ∨ k = dst cd
  | .tload _ | .tstore _ | .selfbalance | .external _ | .query => False
  | .log => True

private theorem permit {cd : CallData} {st : Storage} :
    ∀ a, Allowed (before cd (footprint cd st)) a → rights cd a := by
  have keys : ∀ k, footprint cd st k ≠ none → k = src cd ∨ k = dst cd := by
    intro k own
    by_cases h : k = src cd ∨ k = dst cd
    · exact h
    · exact (own (if_neg h)).elim
  intro a ok
  cases a with
  | sstore k | sload k => exact keys k ok
  | log => trivial
  | tload | tstore | selfbalance | query | external => cases ok

private def owned (cd : CallData) (st : Storage) : Own cd (before cd (footprint cd st)) :=
  ⟨rfl,⟨_,⟨(congrArg _ (stableSrc cd)).trans (fromCell cd st)⟩⟩,
    ⟨_,⟨(congrArg _ (stableDst cd)).trans (toCell cd st)⟩⟩⟩

private theorem entry {cd : CallData} {st : Storage} (apart : Apart cd) (present : cd.present = true)
    (a : st (src cd) < wordMod) (b : st (dst cd) < wordMod) :
    Refines (before cd (footprint cd st)) cd (World.entry st) := by
  refine ⟨apart,present,rfl,?_,?_⟩
  · intro k v h
    change footprint cd st k = some v at h
    unfold footprint at h
    split at h
    · exact Option.some.inj h
    · cases h
  · intro k v h
    change footprint cd st k = some v at h
    unfold footprint at h
    split at h
    · cases h
      rename_i eq
      cases eq with
      | inl e => exact wrap256_of_lt (e.symm ▸ a)
      | inr e => exact wrap256_of_lt (e.symm ▸ b)
    · cases h

private theorem cancel (x y : Nat) : x + y - y = x := by
  induction y with
  | zero => rfl
  | succ y ih => exact (Nat.succ_sub_succ (x+y) y).trans ih

private theorem quotient {n : Nat} (large : wordMod ≤ n) :
    wordMod + wrap256 n ≤ n := by
  have h := divMod n wordMod (by decide)
  generalize n / wordMod = q at h
  cases q with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact False.elim (Nat.not_le_of_lt (Nat.mod_lt n (by decide : 0 < wordMod)) (h ▸ large))
  | succ q =>
    rw [Nat.mul_succ,Nat.add_assoc] at h
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h.symm)

theorem overflow {a c : Nat} (hc : c < wordMod) :
    wrap256 (a + c) < a ↔ wordMod ≤ a + c := by
  constructor
  · intro small
    apply Nat.le_of_not_lt
    intro lt
    rw [wrap256_of_lt lt] at small
    exact Nat.not_le_of_lt small (Nat.le_add_right _ _)
  · intro big
    exact Nat.lt_of_add_lt_add_right (by
      rw [Nat.add_comm (wrap256 _)]
      exact Nat.lt_of_le_of_lt (quotient big) (Nat.add_lt_add_left hc _))

private theorem removeWord {n : Nat} (lt : n < wordMod) : wrap256 (wordMod + n) = n := by
  have h := divMod (wordMod+n) wordMod (by decide)
  generalize (wordMod+n)/wordMod = q at h
  cases q with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add] at h
    have no := Nat.not_le_of_lt (Nat.mod_lt (wordMod+n) (by decide : 0 < wordMod))
    exact (no (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))).elim
  | succ q =>
    cases q with
    | zero =>
      rw [Nat.mul_one] at h
      change wordMod + n = wordMod + wrap256 (wordMod+n) at h
      have drop {x y z : Nat} (e : z + x = z + y) : x = y := by
        rw [Nat.add_comm z x, Nat.add_comm z y] at e
        exact (cancel x z).symm.trans ((congrArg (· - z) e).trans (cancel y z))
      exact drop h.symm
    | succ q =>
      rw [Nat.mul_succ,Nat.mul_succ] at h
      have le : wordMod + wordMod ≤ wordMod + n :=
        Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left wordMod (wordMod * q)) _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm))
      exact (Nat.not_le_of_lt (Nat.add_lt_add_left lt _) le).elim

theorem subtract {a c : Nat} (ha : a < wordMod) (ok : c ≤ a) : minus a c = a - c := by
  unfold minus
  rw [wrap256_of_lt ha,wrap256_of_lt (Nat.lt_of_le_of_lt ok ha)]
  obtain ⟨n,rfl⟩ := Nat.le.dest ok
  rw [Nat.add_comm c,← Nat.add_assoc,cancel,cancel]
  exact removeWord (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ha)

abbrev Term := Command L Done []

def target : Typed.Driver.Target Term (Option Nat) where
  Lowered d := Lower.StateProgram.{0,0,0,0,0,0} runtime ops .empty d
  lower d := Lower.compileRelExcept compilePure compileEffect ⟨1,by decide⟩ .empty d
  fragment p := p.fragment
  gas p := p.gas

def program := (target.prepare transfer).toOption.get (by decide +kernel)
def code := program.val.code
def gas := program.val.gas
def peak := program.val.peak

/-- A successful call commits the event and return word and can affect
only the specified balances. A rejected call commits neither log nor store. -/
def Success (cd : CallData) (st : Storage) (fromAfter toAfter : Nat)
    (ops : List Opcode) (cap : Option Nat) : Prop :=
  ∃ g st', Lower.Within cap g ∧
    Machine.EndsIn cd ops (rights cd) ⟨0,[],World.entry st⟩ g
      (.returned (beBytes 32 1) st' [eventLog cd]) ∧
    st' (src cd) = fromAfter ∧ st' (dst cd) = toAfter ∧
    (∀ k, k ≠ src cd → k ≠ dst cd → st' k = st k)

def Reject (cd : CallData) (st : Storage) (ops : List Opcode) (cap : Option Nat) : Prop :=
  ∃ g, Lower.Within cap g ∧
    Machine.EndsIn cd ops (rights cd) ⟨0,[],World.entry st⟩ g (.reverted [])

def TransferSpec (cd : CallData) (st : Storage) (ops : List Opcode) (cap : Option Nat) : Prop :=
  let a := st (src cd)
  let b := st (dst cd)
  let n := amount cd
  if wrap256 cd.size < 68 then Reject cd st ops cap
  else if wrap256 cd.callvalue = 0 then
   if wrap256 (cd.word 0) / 2^224 = selector then
    if recipientId cd ≥ 2^160 then Reject cd st ops cap
    else if a < n then Reject cd st ops cap
    else if sender cd = recipientId cd then Success cd st a b ops cap
    else if wordMod ≤ b+n then Reject cd st ops cap
    else Success cd st (a-n) (b+n) ops cap
   else Reject cd st ops cap
  else Reject cd st ops cap

section
variable {cd : CallData} {st : Storage} {c : List Opcode}
  (p : Lower.StateProgram.{0,0,0,0,0,0} runtime ops .empty transfer)
  (asm : assemble p.fragment = some c)
  (ref : Refines (before cd (footprint cd st)) cd (World.entry st))

include ref asm

private theorem rejectRun
    (r : transfer.eval model ⟨⟩ (before cd (footprint cd st)) rollback) :
    Reject cd st c p.gas := by
  obtain ⟨g,le,done⟩ := p.abort asm cd (data := []) (verifyTransfer (owned cd st)) r ⟨rfl,rfl⟩ ref
  exact ⟨g,le,done.mono (permit (st := st))⟩

private theorem commitRun {q : Cells} {a b : Nat}
    (h₁ : q (src cd) = some a) (h₂ : q (dst cd) = some b)
    (r : transfer.eval model ⟨⟩ (before cd (footprint cd st)) (answer cd q)) :
    Success cd st a b c p.gas := by
  obtain ⟨g,w,le,done,ref',_⟩ := p.sound asm cd (verifyTransfer (owned cd st)) r ref
  have logs : [eventLog cd] = w.logs := (Prod.mk.inj (Option.some.inj ref'.token)).2
  refine ⟨g,w.storage,le,?_,ref'.cell _ _ h₁,ref'.cell _ _ h₂,?_⟩
  · rw [logs]
    rw [done.noTransient (fun _ h => h) (fun _ h => h), done.noSnapshot (fun _ h => h)] at done
    exact done.mono (permit (st := st))
  · intro k s t
    exact (done.mono (permit (st := st))).frame.1 (fun _ h => h) k (fun h => Or.elim h s t)

private theorem moved {a b : Nat} (ha : a < wordMod) (ok : amount cd ≤ a)
    (space : b + amount cd < wordMod) (ne : sender cd ≠ recipientId cd)
    (r : transfer.eval model ⟨⟩ (before cd (footprint cd st))
      (answer cd (nextCells cd (footprint cd st) a b))) :
    Success cd st (a - amount cd) (b + amount cd) c p.gas := by
  refine commitRun p asm ref ?_ ?_ r
  · unfold nextCells
    rw [PMap.set_other _ (ref.apart ne), PMap.set_same, subtract ha ok]
  · unfold nextCells
    rw [PMap.set_same, wrap256_of_lt space]

private theorem outcome (ha : st (src cd) < wordMod) (hb : st (dst cd) < wordMod) :
    TransferSpec cd st c p.gas := by
  obtain ⟨out,r,_⟩ := (verifyTransfer (owned cd st)).total evidence
  rw [transferResult (fromCell cd st) (toCell cd st) r] at r
  unfold TransferSpec
  dsimp only
  by_cases short : wrap256 cd.size < 68
  · rw [if_pos short] at r ⊢
    exact rejectRun p asm ref r
  rw [if_neg short] at r ⊢
  by_cases paidIn : wrap256 cd.callvalue = 0
  case neg =>
    rw [if_neg paidIn] at r ⊢
    exact rejectRun p asm ref r
  rw [if_pos paidIn] at r ⊢
  unfold dispatched at r
  by_cases ok : wrap256 (cd.word 0) / 2^224 = selector
  · rw [if_pos ok] at r ⊢
    unfold checkedAddress at r
    by_cases canonical : recipientId cd < 2^160
    case neg =>
      rw [if_pos (Nat.le_of_not_lt canonical)]
      rw [if_neg canonical] at r
      exact rejectRun p asm ref r
    rw [if_neg (Nat.not_le_of_lt canonical)]
    rw [if_pos canonical] at r
    unfold approved at r
    rw [wrap256_of_lt ha] at r
    by_cases poor : st (src cd) < amount cd
    · rw [if_pos poor] at r ⊢
      exact rejectRun p asm ref r
    rw [if_neg poor] at r ⊢
    by_cases self : sender cd = recipientId cd
    · rw [if_pos self] at r ⊢
      exact commitRun p asm ref (fromCell cd st) (toCell cd st) r
    rw [if_neg self] at r ⊢
    unfold paid at r
    rw [wrap256_of_lt hb] at r
    have test := overflow (a := st (dst cd)) (c := amount cd)
      (Nat.mod_lt _ (by decide : 0 < wordMod))
    by_cases big : wordMod ≤ st (dst cd) + amount cd
    · rw [if_pos big]
      rw [if_pos (test.mpr big)] at r
      exact rejectRun p asm ref r
    · rw [if_neg big]
      rw [if_neg (fun lt => big (test.mp lt))] at r
      exact moved p asm ref ha (Nat.le_of_not_lt poor) (Nat.lt_of_not_le big) self r
  · rw [if_neg ok] at r ⊢
    exact rejectRun p asm ref r
end

private theorem assembled {a : Typed.Driver.Artifact target} (same : a.source = transfer)
    (cd : CallData) (st : Storage) (apart : Apart cd) (present : cd.present = true)
    (ha : st (src cd) < wordMod) (hb : st (dst cd) < wordMod) :
    TransferSpec cd st a.code a.gas := by
  obtain ⟨p,_,asm,_,_,eg⟩ := a.assembled
  rw [← eg]
  generalize a.source = d at p same
  cases same
  exact outcome p asm (entry apart present ha hb) ha hb

/-- For these emitted bytes, every admitted call has the indicated gas-bounded,
confined execution. A log is committed even on a successful self-transfer. -/
theorem transferCorrect (cd : CallData) (st : Storage) (apart : Apart cd) (present : cd.present = true)
    (fromWord : st (src cd) < wordMod) (toWord : st (dst cd) < wordMod) :
    TransferSpec cd st code gas :=
  assembled program.property cd st apart present fromWord toWord

/-- A successful transfer cannot run under static permissions, including
when a self-transfer would leave all balances unchanged. -/
theorem Success.notStatic {cd : CallData} {st : Storage} {x y : Nat}
    {c : List Opcode} {cap : Option Nat} (ok : Success cd st x y c cap)
    {allowed : Access → Prop} (noLog : ¬allowed .log) {g : Nat} {r : Outcome} :
    ¬ Machine.EndsIn cd c allowed ⟨0,[],World.entry st⟩ g r := by
  intro h
  obtain ⟨_,_,_,run,_⟩ := ok
  obtain ⟨_,eq⟩ := h.toEnds.det run.toEnds
  cases eq
  exact nomatch h.frame.2 noLog

end Sonatina.Examples.Erc20
