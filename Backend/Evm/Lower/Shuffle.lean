import Backend.Evm.Lower.Layout

/-!
# Moving a flat payload and releasing captured inputs

A multi-word value is contiguous, with its first component nearest the top.
Moving a value reaches down to the deepest component. Returning past a frame
only needs to reach beneath the payload, regardless of the frame's size.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Typed.Lower

structure Shuffle (n m : Nat) (rel : List Nat → List Nat → Prop) where
  code : Closed n m
  gas : Nat
  sound : ∀ cd s t, s.length = n → rel s t → Runs code cd s t gas

namespace Shuffle

variable {n m d k h : Nat} {cd : CallData} {s t : List Nat}

private theorem skip (h : Nat) (s : List Nat) : Runs (.skip (h := h)) cd s s 0 := by
  intro _ _ _ _ p
  cases p.skip
  exact .refl _

private def idle {rel : List Nat → List Nat → Prop}
    (e : n = m) (eq : ∀ s t, rel s t → t = s) : Shuffle n m rel :=
  ⟨cast (congr (congrArg Closed rfl) e) (.skip (h := n)), 0, by
    intro cd s t _ a
    rw [eq s t a]
    exact Runs.reindex (skip n s) rfl e⟩

/-- At a fixed depth, a shared word needs a single DUP. Last use rotates the
prefix of live words above the operand, leaving their order intact. -/
private def one (copy : Bool) (d : Nat) (bound : d + copy.toNat ≤ 16)
    (fits : d < h) : Closed h (h + copy.toNat) :=
  match copy with
  | true => .dup ⟨d, bound⟩ fits
  | false => match d with
    | 0 => .skip
    | i + 1 => rotate i bound fits

private def price (copy : Bool) (d : Nat) : Nat := if copy then 3 else d * 3

private theorem runOne (copy : Bool) (bound : d + copy.toNat ≤ 16) (fits : d < h)
    (l : List Nat) (x : Nat) (r : List Nat)
    (hl : l.length = d) (hs : (l ++ x :: r).length = h) :
    Runs (one copy d bound fits) cd (l ++ x :: r)
      (x :: (if copy then l ++ x :: r else l ++ r)) (price copy d) := by
  cases copy
  · cases d with
    | zero =>
      cases List.length_eq_zero_iff.mp hl
      exact skip h _
    | succ i => exact rotateRuns bound fits l hl hs
  · exact Runs.dupAt bound fits hl hs

/-- Every rotation or duplication exposes the next component at exactly the
same depth. For example a shared triple at offset two emits DUP5 three times. -/
private def block (copy : Bool) (d : Nat) (bound : d + copy.toNat ≤ 16)
    (fits : d < h) : (k : Nat) → Closed h (h + k * copy.toNat)
  | 0 => cast (congr (congrArg Closed rfl) (by rw [Nat.zero_mul, Nat.add_zero])) (.skip (h := h))
  | k + 1 =>
    let f := block copy d bound fits k
    let g := one copy d bound (Nat.lt_of_lt_of_le fits (Nat.le_add_right h (k * copy.toNat)))
    cast (congr (congrArg Closed rfl) (by rw [Nat.succ_mul, Nat.add_assoc])) (f.before g)

private theorem runBlock (copy : Bool) (bound : d + copy.toNat ≤ 16) (fits : d < h)
    (l v r : List Nat) (hv : v.length = k) (hd : l.length + k = d + 1)
    (hs : (l ++ (v ++ r)).length = h) :
    Runs (block copy d bound fits k) cd (l ++ (v ++ r))
      (v ++ (if copy then l ++ (v ++ r) else l ++ r)) (price copy d * k) := by
  induction k generalizing l v with
  | zero =>
    cases List.length_eq_zero_iff.mp hv
    rw [block]
    cases copy <;> exact Runs.reindex (skip h _) rfl (by rw [Nat.zero_mul, Nat.add_zero])
  | succ k ih =>
    cases v with
    | nil => cases hv
    | cons x xs =>
      rw [List.cons_append] at hs
      have hp : (l ++ [x]).length + k = d + 1 := by
        rw [len, Nat.add_assoc, Nat.add_comm [x].length k]
        exact hd
      have sig : (l ++ [x]) ++ (xs ++ r) = l ++ x :: (xs ++ r) := cat l [x] (xs ++ r)
      have run : Runs _ _ _ _ _ := ih (l ++ [x]) xs (Nat.succ.inj hv) hp (sig.symm ▸ hs)
      rw [sig, cat l [x] r] at run
      have depth : (xs ++ l).length = d := by
        rw [len, Nat.succ.inj hv, Nat.add_comm]
        exact Nat.succ.inj hd
      have next := Nat.lt_of_lt_of_le fits (Nat.le_add_right h (k * copy.toNat))
      rw [block, Nat.mul_succ]
      intro _ _ _ w p
      refine Runs.reindex (Runs.then run ?_) rfl (by rw [Nat.succ_mul, Nat.add_assoc]) w p
      cases copy
      · have hh : ((xs ++ l) ++ x :: r).length = h + k * false.toNat := by
          rw [len, depth, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm d, ← hd]
          rw [len, List.length_cons, len, Nat.succ.inj hv, Nat.add_right_comm k _ 1, ← Nat.add_assoc] at hs
          rw [show false.toNat = 0 from rfl, Nat.mul_zero]
          exact hs
        have q : Runs _ _ _ _ _ := runOne false bound next (xs ++ l) x r depth hh (cd := cd)
        rw [cat, cat] at q
        exact @q
      · have hh : ((xs ++ l) ++ x :: (xs ++ r)).length = h + k * true.toNat := by
          rw [cat, len, Nat.succ.inj hv, hs, Nat.add_comm, show true.toNat = 1 from rfl, Nat.mul_one]
        have q : Runs _ _ _ _ _ := runOne true bound next (xs ++ l) x (xs ++ r) depth hh (cd := cd)
        rw [cat] at q
        exact @q

/-- Remove a single word beneath a payload. -/
private def remove (k : Nat) (width : k ≤ 16) (fits : k ≤ h) : Closed (h + 1) h :=
  match k with
  | 0 => .pop
  | j+1 => .before (rotate j width (Nat.succ_le_succ fits)) .pop

private theorem runRemove (width : k ≤ 16) (fits : k ≤ h) (v : List Nat) (x : Nat) (r : List Nat)
    (hv : v.length = k) (hs : (v ++ r).length = h) :
    Runs (remove k width fits) cd (v ++ x :: r) (v ++ r) (k*3 + 2) := by
  cases k with
  | zero =>
    cases List.length_eq_zero_iff.mp hv
    exact Runs.pop hs
  | succ k =>
    have h1 : (v ++ x :: r).length = h+1 := by
      rw [← hs, len, len, List.length_cons, Nat.add_assoc]
    intro _ _ _ w p
    exact Runs.then (rotateRuns width (Nat.succ_le_succ fits) v hv h1) (Runs.pop hs) w p

private def release (k : Nat) (width : k ≤ 16) (fits : k ≤ h) :
    (off : Nat) → Closed (h + off) h
  | 0 => .skip
  | off+1 =>
    .before (remove k width (Nat.le_trans fits (Nat.le_add_right h off)))
      (release k width fits off)

private theorem runRelease (width : k ≤ 16) (fits : k ≤ h) (off : Nat)
    (v l r : List Nat) (hv : v.length = k) (hl : l.length = off)
    (hs : (v ++ (l ++ r)).length = h + off) :
    Runs (release k width fits off) cd (v ++ (l ++ r)) (v ++ r) (off * (k*3 + 2)) := by
  induction l generalizing off with
  | nil =>
    cases hl
    rw [List.length_nil, Nat.zero_mul]
    intro _ _ _ w p
    exact skip h _ w p
  | cons x l ih =>
    cases hl
    have h1 : (v ++ (l ++ r)).length = h + l.length := by
      apply Nat.succ.inj
      rw [len]
      rw [List.cons_append, len, List.length_cons] at hs
      exact hs
    rw [List.length_cons, release, Nat.succ_mul, Nat.add_comm (_ * _)]
    intro _ _ _ w p
    exact Runs.then (runRemove width (Nat.le_trans fits (Nat.le_add_right h l.length)) v x _ hv h1)
      (ih _ rfl h1) w p

end Shuffle
open Shuffle in
/-- Bring an operand to the top. A last use already at the top costs nothing,
even if the operand is wider than the machine's SWAP window. -/
def move (off k tail : Nat) (copy : Bool) :
    Option (Shuffle (off+k+tail) ((if copy then off+k+tail else off+tail)+k)
      (fun s t => ∃ l v r : List Nat, l.length = off ∧ v.length = k ∧
        s = l ++ v ++ r ∧ t = v ++ (if copy then s else l ++ r))) :=
  if empty : k = 0 then
    some (idle (by cases copy <;> rw [empty] <;> rfl) (by
      rintro _ _ ⟨l,v,r,_,hv,rfl,rfl⟩
      cases List.length_eq_zero_iff.mp (hv.trans empty)
      rw [nilR]
      cases copy <;> rfl))
  else if top : off = 0 ∧ copy = false then
    some (idle (by rw [top.1, top.2, Nat.zero_add, Nat.add_comm k tail]; exact congrArg (· + k) (Nat.zero_add _).symm) (by
      rintro _ _ ⟨l,v,r,hl,_,rfl,rfl⟩
      cases List.length_eq_zero_iff.mp (hl.trans top.1)
      rw [top.2]
      rfl))
  else
    let d := (off + k).pred
    if bound : d + copy.toNat ≤ 16 then
      have eq : d + 1 = off + k := Nat.succ_pred_eq_of_pos
        (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero empty) (Nat.le_add_left _ _))
      have fits : d < off + k + tail := Nat.le_trans (Nat.le_of_eq eq) (Nat.le_add_right _ _)
      have size : off+k+tail + k * copy.toNat = (if copy then off+k+tail else off+tail)+k := by
        cases copy
        · rw [show false.toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.add_right_comm off]
          rfl
        · rw [show true.toNat = 1 from rfl, Nat.mul_one]
          rfl
      some ⟨cast (congr (congrArg Closed rfl) size) (block copy d bound fits k),
        price copy d * k, by
          rintro cd _ _ hs ⟨l,v,r,hl,hv,rfl,rfl⟩
          rw [cat] at hs ⊢
          intro _ _ _ w p
          exact Runs.reindex (runBlock copy bound fits l v r hv (by rw [hl, eq]) hs) rfl size w p⟩
    else none

open Shuffle in
/-- Remove exactly the skipped frame beneath the exiting payload. Each
rotation reaches through the payload alone, even on a long bypass. -/
def clear (k off tail : Nat) :
    Option (Shuffle (k+off+tail) (k+tail)
      (fun s t => ∃ v l r : List Nat, v.length = k ∧ l.length = off ∧
        s = v ++ l ++ r ∧ t = v ++ r)) :=
  if empty : off = 0 then
    some (idle (by rw [empty]; rfl) (by
      rintro _ _ ⟨v,l,r,_,hl,rfl,rfl⟩
      cases List.length_eq_zero_iff.mp (hl.trans empty)
      rw [nilR]))
  else if width : k ≤ 16 then
    let fits := Nat.le_add_right k tail
    let size := Nat.add_right_comm k tail off
    some ⟨cast (congr (congrArg Closed size) rfl) (release k width fits off),
      off * (k*3 + 2), by
        rintro cd _ _ hs ⟨v,l,r,hv,hl,rfl,rfl⟩
        rw [cat] at hs ⊢
        intro _ _ _ w p
        exact Runs.reindex (runRelease width fits off v l r hv hl (hs.trans size.symm)) size rfl w p⟩
  else none

/-- Remove an arbitrary number of words immediately below a payload. -/
structure Release (n k d : Nat) where
  code : Closed (n+d+k) (n+k)
  gas : Nat
  sound : ∀ cd {s p F : List Nat}, s.length = k → p.length = d → F.length = n →
    Runs code cd (s ++ (p ++ F)) (s ++ F) gas

def release (n k d : Nat) : Option (Release n k d) := do
  let z ← clear k d n
  have i : k+d+n = n+d+k := by rw [Nat.add_comm (k+d), Nat.add_comm k, Nat.add_assoc]
  have o : k+n = n+k := Nat.add_comm _ _
  return ⟨cast (congr (congrArg Closed i) o) z.code, z.gas, by
    intro cd s p F hs hp hf
    refine Runs.reindex (z.sound cd _ _ ?_ ?_) i o
    · rw [len,len, hs,hp,hf,Nat.add_assoc]
    · exact ⟨s,p,F,hs,hp,(cat _ _ _).symm,rfl⟩⟩

end Sonatina.Typed.Lower
