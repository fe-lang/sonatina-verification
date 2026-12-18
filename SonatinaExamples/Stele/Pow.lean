import Frontend.Stele
import Frontend.Stele.Contracts
import SonatinaExamples.Stele.Compiler
import SonatinaExamples.Stele.Verify
import SonatinaExamples.Stele.ABI

/-! # Total verification of the guarded exponentiation loop -/

set_option autoImplicit false
namespace SonatinaExamples.Stele.Pow
open Sonatina Sonatina.Sequent _root_.Frontend.Stele

private theorem doubling (i : Nat) : 2 ^ i < 2 ^ (i + 1) := by
  rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

private theorem powerFits {n : Nat} (h : n < 256) : 2 ^ n < wordMod := by
  have go {k : Nat} (lt : n+1 ≤ k) : 2 ^ n < 2 ^ k := by
    induction lt with
    | refl => exact doubling n
    | step _ ih => exact Nat.lt_trans ih (doubling _)
  exact go h

private theorem decrease {n i : Nat} (lt : i < n) : n - (i+1) < n - i := by
  have pos {x y : Nat} (h : y < x) : 0 < x - y := by
    induction y generalizing x with
    | zero => exact h
    | succ y ih =>
      cases x with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ x => rw [Nat.succ_sub_succ]; exact ih (Nat.lt_of_succ_lt_succ h)
  rw [Nat.sub_succ]
  exact Nat.sub_one_lt (Nat.ne_of_gt (pos lt))

private theorem succEq {i n : Nat} (h : i < n) (hn : n < 256) :
    wrap256 (i + 1) = i + 1 :=
  wrap256_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt h hn) (by decide))

private theorem doubleEq {i n : Nat} (h : i < n) (hn : n < 256) :
    wrap256 (2 ^ i * 2) = 2 ^ (i+1) := by
  rw [← Nat.pow_succ]
  exact wrap256_of_lt (powerFits (Nat.lt_of_le_of_lt h hn))

/-- The selector and length guards apply before the transition is entered.
The exponent is the normalized input word. -/
def expected (f : CallEnv.Fields Nat) : Option Nat :=
  if wrap256 f.calldatasize < 4 then none else
  if wrap256 (wrap256 (f.calldataload 0) / 2^224) = 0x442b7ffb then
    if (36 ≤ wrap256 f.calldatasize ∧ wrap256 f.calldatasize < 2^255 + 4) then
      if wrap256 f.callvalue = 0 then
        if wrap256 (f.calldataload 4) < 256 then some (2^wrap256 (f.calldataload 4)) else none
      else none
    else none
  else none

open Sonatina.Typed.Lower (callFields)

/-- In a representable ABI buffer, this is exactly a four-byte selector
followed by one big-endian exponent. -/
theorem expectedABI (cd : CallData) (h : cd.size < wordMod) :
    expected (callFields cd) =
      if (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ readBE 4 cd.bytes = 0x442b7ffb ∧
          wrap256 cd.callvalue = 0 ∧ cd.word 4 < 256 then some (2^cd.word 4) else none := by
  unfold expected
  rw [ABI.size cd h, ABI.pick, ABI.arg, ABI.value]
  by_cases ok : (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ readBE 4 cd.bytes = 0x442b7ffb ∧
      wrap256 cd.callvalue = 0 ∧ cd.word 4 < 256
  · have long : ¬ cd.size < 4 := Nat.not_lt_of_ge (Nat.le_trans (by decide) ok.1.1)
    rw [if_pos ok, if_neg long, if_pos ok.2.1, if_pos ok.1, if_pos ok.2.2.1, if_pos ok.2.2.2]
  · rw [if_neg ok]
    by_cases short : cd.size < 4
    · exact if_pos short
    rw [if_neg short]
    by_cases sel : readBE 4 cd.bytes = 0x442b7ffb
    · rw [if_pos sel]
      by_cases len : 36 ≤ cd.size ∧ cd.size < 2^255 + 4
      · rw [if_pos len]
        by_cases paid : wrap256 cd.callvalue = 0
        · rw [if_pos paid]
          exact if_neg (fun small => ok ⟨len,sel,paid,small⟩)
        · exact if_neg paid
      · exact if_neg len
    · exact if_neg sel

def powTerm : Term := ((elaborate pow).toOption.bind returning).get (by decide +kernel)

/- The support normal form checks that only n is captured and only r
   survives the join. Its equality to the dispatcher keeps elaboration
   separate from the symbolic loop induction. -/

private def power : Command L [W] [W] :=
  .cut (.const .one) (.right .nil) (.muTilde
  (.cut (.const .zero) (.right (.right .nil)) (.muTilde
  (.join
    (.cut (.pair .var (.left (.right .nil)) .var)
      (.left (.left (.right .nil)))
      (.loop (.splitBoth
        (.cut (.prim .lt (.pair .var (.left (.right .nil)) .var))
          (.both (.right (.left .nil)))
          (.caseSum
            (.drop (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) .covar))
            (.both (.both .nil)) (.right (.left .nil))
            (.drop
              (.cut (.prim .mul (.pair .var (.left .nil) (.const (.literal 2)))) (.right (.left .nil))
                (.muTilde
                  (.cut (.prim .add (.pair .var (.left .nil) (.const .one))) (.right (.left .nil))
                    (.muTilde (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) .covar))))))))))
    ) (.left (.left (.left .nil))) (.right .nil)
    (.splitSnd (.cut .var (.left .nil) .covar))))))

private def bad : Consumer L .one [] [] := .drop (.perform (.inr (.inr .revert)) .unit .nil .absurd)

private def paid : Command L [W] [W] :=
  .perform (.inl .callvalue) .unit (.right .nil)
    (.muTilde (.cut (.prim .eq (.pair .var (.left .nil) (.const .zero))) (.left (.right .nil))
      (.caseSum bad (.right .nil) (.right .nil) (.drop
        (.cut (.prim .lt (.pair .var (.left .nil) (.const (.literal 256)))) (.both .nil)
          (.caseSum bad (.right .nil) (.right .nil) (.drop power)))))))

private def matchSize : Command L [W] [W] :=
  .perform (.inl .calldataload) (.const .zero) (.right .nil)
    (.muTilde (.cut (.prim .eq (.pair (.prim .div (.pair .var (.left .nil) (.const (.literal (2^224)))))
        (.left .nil) (.const (.literal 0x442b7ffb)))) (.left (.right .nil))
      (.caseSum bad (.right .nil) (.right .nil) (.drop
        (.cut (.prim .lt (.pair .var (.left .nil) (.const (.literal 36)))) (.both .nil)
          (.caseSum (.drop
            (.cut (.prim .lt (.pair .var (.left .nil) (.const (.literal (2^255+4))))) (.left .nil)
              (.caseSum bad .nil (.right .nil) (.drop
                (.perform (.inl .calldataload) (.const (.literal 4)) .nil (.muTilde paid))))))
            (.left .nil) (.left .nil) bad))))))

private def shape : Command L [] [W] :=
  .perform (.inl .calldatasize) .unit .nil (.muTilde
    (.cut (.prim .lt (.pair .var (.left .nil) (.const (.literal 4)))) (.both .nil)
      (.caseSum (.drop matchSize) (.left .nil) (.left .nil) bad)))

private theorem normalized : powTerm = shape := by with_unfolding_all rfl

/-- On each back edge the counter i increases, the remaining rank n - i
decreases, and the new accumulator is twice its previous value. -/
private def verifyBody (s : State) :
    Command.Verify ops spec true (Result s (expected s.fields)) shape ⟨⟩ s := by
  refine readField (.muTilde (.cut (checked (P := wrap256 s.fields.calldatasize < 4)
    (fun h => fail (if_pos h)) (fun hl => .drop ?_))))
  rw [expected, if_neg hl]
  refine readField (.muTilde (.cut (checked
    (P := wrap256 (wrap256 (s.fields.calldataload 0) / 2^224) = 0x442b7ffb)
    (fun he => .drop ?_) (fun h => fail (if_neg h)))))
  rw [if_pos he]
  refine .cut (checked (P := wrap256 s.fields.calldatasize < 36)
    (fun h => fail (if_neg (fun ok => Nat.not_lt_of_ge ok.1 h))) (fun lo => .drop ?_))
  refine .cut (checked (P := wrap256 s.fields.calldatasize < 2^255 + 4)
    (fun hi => .drop ?_) (fun h => fail (if_neg (fun ok => h ok.2))))
  rw [if_pos (And.intro (Nat.le_of_not_lt lo) hi)]
  refine readField (.muTilde (readField (.muTilde (.cut (checked (P := wrap256 s.fields.callvalue = 0)
    (fun hv => .drop ?_) (fun h => fail (if_neg h)))))))
  rw [if_pos hv]
  let v := s.fields.calldataload 4
  let n := wrap256 v
  refine .cut (checked (P := n < 256) (fun hn => .drop ?_) (fun h => fail (if_neg h)))
  rw [if_pos hn]
  let mid := fun (a : Nat × Nat) (t : State) => PLift (a.2 = 2 ^ n ∧ s = t)
  let inv := fun (m : Nat) (a : Nat × Nat) (t : State) =>
    PLift (m = n - a.1 ∧ a.2 = 2 ^ a.1 ∧ a.1 ≤ n ∧ s = t)
  refine .cut (.muTilde (.cut (.muTilde (.join mid (.cut (.loopCount inv n ⟨rfl,rfl,Nat.zero_le _,rfl⟩ ?_)) ?_))))
  · rintro m ⟨i,r⟩ t ⟨eq,hr,le,same⟩
    change @Eq Nat r (Nat.pow 2 i) at hr
    change m = Nat.sub n i at eq
    subst r m
    refine .splitBoth (.cut (checked (P := wrap256 i < n) (fun lt => .drop ?_) (fun ge => .drop ?_)))
    · rw [wrap256_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt le hn) (by decide))] at lt
      refine .cut (.muTilde (.cut (.muTilde (.cut (.covar ?_)))))
      change Prev inv _ (wrap256 (Nat.succ i), wrap256 (Nat.mul (Nat.pow 2 i) 2)) _
      erw [succEq lt hn, doubleEq lt hn]
      exact ⟨_,⟨decrease lt⟩,⟨rfl,rfl,lt,same⟩⟩
    · rw [wrap256_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt le hn) (by decide))] at ge
      exact .cut (.covar ⟨congrArg (fun j => 2 ^ j) (Nat.le_antisymm le (Nat.le_of_not_lt ge)),same⟩)
  · rintro ⟨i,r⟩ t ⟨hr,same⟩
    exact .splitSnd (.cut (.covar ⟨congrArg some hr.symm, same⟩))

/-- Total correctness of the actual elaborated dispatcher. -/
def verify (s : State) :
    Command.Verify ops spec true (Result s (expected s.fields)) powTerm ⟨⟩ s :=
  normalized.symm ▸ verifyBody s

def artifact : Artifact powTerm := (compile powTerm).toOption.get (by decide +kernel)

theorem run (cd : CallData) (w : World) :
    ∃ g, Backend.Within artifact.val.metrics.gas g ∧
      Machine.EndsIn cd artifact.val.code (fun _ => False) ⟨0,[],w⟩ g
        (outcome w (expected (callFields cd))) :=
  execute artifact cd w _ (verify (entry cd w))

/-- Exactly the valid argument, selector, size and payment combination
returns 2^n. All others revert. The access policy admits no storage or log
instructions on either path. -/
theorem runABI (cd : CallData) (w : World) (h : cd.size < wordMod) :
    ∃ g, Backend.Within artifact.val.metrics.gas g ∧
      Machine.EndsIn cd artifact.val.code (fun _ => False) ⟨0,[],w⟩ g
        (outcome w (if (36 ≤ cd.size ∧ cd.size < 2^255 + 4) ∧ readBE 4 cd.bytes = 0x442b7ffb ∧
          wrap256 cd.callvalue = 0 ∧ cd.word 4 < 256 then some (2^cd.word 4) else none)) := by
  rw [← expectedABI cd h]
  exact run cd w

/-- On a canonical one-argument payload, the selector, payment, and
exponent tests completely determine the return or revert. -/
theorem runPacked (cd : CallData) (w : World) (sel n : Nat)
    (pack : cd.bytes = beBytes 4 sel ++ beBytes 32 n) (hs : sel < 2^32) (hn : n < wordMod) :
    ∃ g, Backend.Within artifact.val.metrics.gas g ∧
      Machine.EndsIn cd artifact.val.code (fun _ => False) ⟨0,[],w⟩ g
        (outcome w (if sel = 0x442b7ffb ∧ wrap256 cd.callvalue = 0 ∧ n < 256 then
          some (2^n) else none)) := by
  have len : cd.size = 36 := by rw [CallData.size, pack]; rfl
  have pick : readBE 4 cd.bytes = sel := by rw [← ABI.selectorOf, pack, ABI.selector sel _ hs]
  have arg : cd.word 4 = n := by rw [CallData.word, pack, ABI.argument sel n hn]
  have run := runABI cd w (len.symm ▸ (by decide : 36 < wordMod))
  rw [pick, arg] at run
  by_cases ok : sel = 0x442b7ffb ∧ wrap256 cd.callvalue = 0 ∧ n < 256
  · rw [if_pos ok]
    rw [if_pos (And.intro (show 36 ≤ cd.size ∧ cd.size < 2^255+4 by rw [len]; decide) ok)] at run
    exact run
  · rw [if_neg ok]
    rw [if_neg (fun x => ok x.2)] at run
    exact run

end SonatinaExamples.Stele.Pow
