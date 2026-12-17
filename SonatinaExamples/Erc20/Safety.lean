import SonatinaExamples.Erc20.Source

/-! # Ownership and safety of the transfer

Each load and store takes a singleton out of the owned balance map.
The two keys can coincide. The event consumes the scratch token only
after the balance join, which may preserve both cells unchanged.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Erc20
open Prelude Sequent Binding Container Relational

abbrev Cell (s : Cells) (k : Nat) := (v : Nat) × PLift (s k = some v)

def tokenEq {s t : R} (σ : PRSA.Sep s PRSA.unit t) : s.1 = t.1 :=
  (PRSA.idRightInv σ).1.down.down

def keep {s f t : R} (σ : PRSA.Sep s f t) {k v : Nat} (h : s.2 k = some v) :
    t.2 k = some v := by
  have j : PRSA.Join (s.2 k) (f.2 k) (t.2 k) := σ.2 k
  rw [h] at j
  rw [PMap.frameFree j (fun h => nomatch h)] at j
  exact j.down.down.symm

private def rest (s : Cells) (k : Nat) : Cells := fun j => if j = k then none else s j

private def carve {s : R} {k v : Nat} (h : s.2 k = some v) :
    PRSA.Sep ((none, PMap.single k v) : R) (s.1, rest s.2 k) s := by
  refine ⟨⟨⟨rfl⟩⟩,?_⟩
  intro j
  change PRSA.Join (PMap.single (A := fun _ => Nat) k v j) (rest s.2 k j) (s.2 j)
  unfold rest
  by_cases e : j = k
  · subst j
    rw [h,PMap.single_same,if_pos rfl]
    exact PRSA.Join.owned _
  · rw [PMap.single_other e,if_neg e]
    exact ⟨⟨rfl⟩⟩

private theorem after {s u t : R} {k v : Nat}
    (σ : PRSA.Sep u (s.1,rest s.2 k) t)
    (h : Heap.PointsTo k v u.2) (tok : u.1 = none) : t.1 = s.1 ∧ ∀ j, j ≠ k → t.2 j = s.2 j := by
  have q : PRSA.Join u.1 s.1 t.1 := σ.1
  rw [tok] at q
  refine ⟨q.down.down.symm,?_⟩
  intro j ne
  have p : PRSA.Join (u.2 j) (rest s.2 k j) (t.2 j) := σ.2 j
  rw [h.free ne, rest,if_neg ne] at p
  exact p.down.down.symm

set_option backward.match.sparseCases false in
abbrev Safe {X : Type} : Out R Stop X → Type
  | .inl (.inl ()) => Empty
  | _ => Unit

def verifyFail {D : Ctx Unit} {Q : Out R Stop (ExitVal V D) → Type} {s : R}
    (abort : Q (.inl (.inr ()))) :
    Consumer.Verify ops spec Q reject ⟨⟩ () s := by
  refine .drop (.perform {px := ⟨⟩,sep := PRSA.idRight s,qx := ⟨⟩} ?_ (fun x => PEmpty.elim x))
  intro e h
  have eq : e = (.inr () : Stop) := Sum.inl.inj h.down.down
  exact eq.symm ▸ abort

def casesVerify {Γl Γr Γ D : Ctx Unit} {l : Consumer L .one D Γl} {r : Consumer L .one D Γr}
    {Q : Out R Stop (ExitVal V D) → Type}
    {c : Cover Γl Γr Γ} {ρ : Env V Γ} {t : R} (x : Val V Bit)
    (no : Consumer.Verify ops spec Q l (c.split ρ).1 () t)
    (yes : Consumer.Verify ops spec Q r (c.split ρ).2 () t) :
    Consumer.Verify ops spec Q (.caseSum l c r) ρ x t := by
  cases x with
  | inl a => cases a; exact .inl no
  | inr b => cases b; exact .inr yes

abbrev mid (cd : CallData) (_ : Val V (.one : Ty Unit)) (s : R) :=
  PLift (s.1 = some (cd,[]))

abbrev Ready (cd : CallData) : Out R Stop (ExitVal V Notify) → Type := StepPost (mid cd) (Safe (X := ExitVal V Done))

def verifyWrites {cd : CallData} {s : R} {i j : Nat} (a b c : Nat)
    (tok : s.1 = some (cd,[])) (si : Cell s.2 (wrap256 i)) (sj : Cell s.2 (wrap256 j)) :
    Command.Verify ops spec (Ready cd) writes ⟨b,j,a,i,c,⟨⟩⟩ s := by
  refine .perform {px := ⟨si.1,Heap.PointsTo.single _ _⟩,sep := carve si.2.down,qx := ⟨⟩}
    (fun _ h => h.down.elim) ?_
  rintro _ t ⟨u,σ,⟨n⟩,h⟩
  have info := after σ h n
  have cell : Cell t.2 (wrap256 j) := by
    by_cases e : wrap256 j = wrap256 i
    · exact ⟨_,⟨e.symm ▸ keep σ h.cell⟩⟩
    · exact ⟨sj.1,⟨(info.2 _ e).trans sj.2.down⟩⟩
  refine .drop (.perform {px := ⟨cell.1,Heap.PointsTo.single _ _⟩,sep := carve cell.2.down,qx := ⟨⟩}
    (fun _ q => q.down.elim) ?_)
  rintro _ t' ⟨u',σ',⟨n'⟩,h'⟩
  exact .drop (.cut (.covar ⟨(after σ' h' n').1.trans (info.1.trans tok)⟩))

def verifyCredit {cd : CallData} {s : R} {i j : Nat} (a b c : Nat)
    (tok : s.1 = some (cd,[])) (si : Cell s.2 (wrap256 i)) (sj : Cell s.2 (wrap256 j)) :
    Command.Verify ops spec (Ready cd) credit ⟨b,j,a,i,c,⟨⟩⟩ s := by
  refine .cut (.muTilde (.cut (casesVerify _ (.drop (verifyWrites _ _ _ tok si sj))
    (verifyFail ()))))

def ownSlot {cd : CallData} {s t u : R}
    (σ : PRSA.Sep u PRSA.unit t) (token : u.1 = some (cd,[])) (same : u.2 = s.2) :
    t.1 = some (cd,[]) ∧ ∀ k, t.2 k = s.2 k :=
  ⟨(tokenEq σ).symm.trans token,fun k =>
    ((PRSA.idRightInv σ).2 k).down.down.symm.trans (congrFun same k)⟩

def verifyRecipient {cd : CallData} {s : R} {i : Nat} (a c : Nat)
    (tok : s.1 = some (cd,[])) (si : Cell s.2 (wrap256 i)) (sj : Cell s.2 (wrap256 (dst cd))) :
    Command.Verify ops spec (Ready cd) recipient ⟨a,i,recipientId cd,c,⟨⟩⟩ s := by
  refine .perform {px := ⟨_,⟨tok⟩⟩,sep := PRSA.idRight s,qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro j t ⟨u,σ,⟨e⟩,⟨h⟩,⟨g⟩⟩
  have eq : j = dst cd := e
  subst j
  have info := ownSlot (s := s) σ h g
  have kj := (info.2 _).trans sj.2.down
  refine .muTilde (.perform {px := ⟨_,Heap.PointsTo.single _ _⟩,sep := carve kj,qx := ⟨⟩}
    (fun _ q => q.down.elim) ?_)
  rintro b t' ⟨u',σ',⟨n⟩,_,cell⟩
  have ret := after σ' cell n
  have loc : Cell t'.2 (wrap256 i) := by
    by_cases same : wrap256 i = wrap256 (dst cd)
    · exact ⟨_,⟨(congrArg t'.2 same).trans (keep σ' cell.cell)⟩⟩
    · exact ⟨si.1,⟨(ret.2 _ same).trans ((info.2 _).trans si.2.down)⟩⟩
  exact .muTilde (verifyCredit a b c (ret.1.trans info.1) loc ⟨_,⟨keep σ' cell.cell⟩⟩)

def verifyDebit {cd : CallData} {s : R} {i : Nat} (a c : Nat)
    (tok : s.1 = some (cd,[])) (si : Cell s.2 (wrap256 i)) (sj : Cell s.2 (wrap256 (dst cd))) :
    Command.Verify ops spec (Ready cd) debit ⟨a,i,sender cd,recipientId cd,c,⟨⟩⟩ s :=
  .cut (casesVerify _ (.drop (.cut (casesVerify _
    (.drop (verifyRecipient a c tok si sj)) (.drop (.cut (.covar ⟨tok⟩)))))) (verifyFail ()))

structure Own (cd : CallData) (s : R) where
  tok : s.1 = some (cd,[])
  fst : Cell s.2 (wrap256 (src cd))
  snd : Cell s.2 (wrap256 (dst cd))

def Own.next {cd : CallData} {s t u : R} (ok : Own cd s)
    (σ : PRSA.Sep u PRSA.unit t) (token : u.1 = some (cd,[])) (same : u.2 = s.2) :
    Own cd t :=
  let h := ownSlot (s := s) σ token same
  ⟨h.1,⟨_,⟨(h.2 _).trans ok.fst.2.down⟩⟩,⟨_,⟨(h.2 _).trans ok.snd.2.down⟩⟩⟩

def verifyBalances {cd : CallData} {s : R} (ok : Own cd s) :
    Command.Verify ops spec (Ready cd) balances ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩ s := by
  refine .perform {px := ⟨_,⟨ok.tok⟩⟩,sep := PRSA.idRight s,qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro i t ⟨u,σ,⟨e⟩,⟨h⟩,⟨g⟩⟩
  have eq : i = src cd := e
  subst i
  have more := ok.next σ h g
  refine .muTilde (.perform {px := ⟨_,Heap.PointsTo.single _ _⟩,sep := carve more.fst.2.down,qx := ⟨⟩}
    (fun _ q => q.down.elim) ?_)
  rintro b t' ⟨u',σ',⟨n⟩,_,cell⟩
  have ret := after σ' cell n
  have loc : Cell t'.2 (wrap256 (dst cd)) := by
    by_cases same : wrap256 (dst cd) = wrap256 (src cd)
    · exact ⟨_,⟨(congrArg t'.2 same).trans (keep σ' cell.cell)⟩⟩
    · exact ⟨more.snd.1,⟨(ret.2 _ same).trans more.snd.2.down⟩⟩
  exact .muTilde (verifyDebit b _ (ret.1.trans more.tok) ⟨_,⟨keep σ' cell.cell⟩⟩ loc)

/-- Logging needs the exclusive scratch capability and no balance cells.
The join retains the entire balance map as an internal frame. -/
private def emitted {cd : CallData} {s : R} (ht : s.1 = some (cd,[])) :
    Consumer.Verify ops spec Safe event ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩ () s := by
  let own : R := (s.1,PRSA.unit)
  have tok : own.1 = some (cd,[]) := ht
  have σ : PRSA.Sep own (none,s.2) s := ⟨PRSA.idRight s.1,PRSA.idLeft s.2⟩
  have small : Command.Verify ops spec Safe emitOnly ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩ own :=
    .perform {px := ⟨⟨rfl⟩,_,⟨tok⟩⟩,sep := PRSA.idRight own,qx := ⟨⟩}
      (fun _ h => h.down.elim) (fun _ _ _ => .drop (.cut (.covar ())))
  refine .drop ((small.frameIn σ).mapQ ?_)
  intro out h
  cases out with
  | inl _ => exact h.down
  | inr _ => exact ()

def verifyBody {cd : CallData} {s : R} (ok : Own cd s) :
    Command.Verify ops spec Safe body ⟨⟩ s := by
  refine .perform {px := ⟨_,⟨ok.tok⟩⟩,sep := PRSA.idRight s,qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro a t ⟨u,σ,⟨e⟩,⟨h⟩,⟨g⟩⟩
  have ea : a = amount cd := e
  subst a
  have ok1 := ok.next σ h g
  refine .muTilde (.perform {px := ⟨_,⟨ok1.tok⟩⟩,sep := PRSA.idRight t,qx := ⟨⟩}
    (fun _ h => h.down.elim) ?_)
  rintro j t' ⟨u',σ',⟨ej⟩,⟨h'⟩,⟨g'⟩⟩
  have eqj : j = recipientId cd := ej
  subst j
  have ok2 := ok1.next σ' h' g'
  refine .muTilde (.cut (casesVerify _ (verifyFail ()) (.drop ?_)))
  refine .perform {px := ⟨_,⟨ok2.tok⟩⟩,sep := PRSA.idRight t',qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro i t'' ⟨u'',σ'',⟨ei⟩,⟨h''⟩,⟨g''⟩⟩
  have eqi : i = sender cd := ei
  subst i
  refine .muTilde (.join (mid cd) (verifyBalances (ok2.next σ'' h'' g'')) ?_)
  rintro _ t₃ ⟨ht⟩
  exact emitted ht

def verifySelector {cd : CallData} {s : R} (ok : Own cd s) : Command.Verify ops spec Safe bySelector ⟨⟩ s := by
  refine .perform {px := ⟨_,⟨ok.tok⟩⟩,sep := PRSA.idRight s,qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro _ t ⟨u,σ,_,⟨h⟩,⟨g⟩⟩
  exact .muTilde (.cut (casesVerify _ (verifyFail ()) (.drop (verifyBody (ok.next σ h g)))))

def verifyValue {cd : CallData} {s : R} (ok : Own cd s) : Command.Verify ops spec Safe nonpayable ⟨⟩ s := by
  refine .perform {px := ⟨_,⟨ok.tok⟩⟩,sep := PRSA.idRight s,qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro _ t ⟨u,σ,_,⟨h⟩,⟨g⟩⟩
  exact .muTilde (.cut (casesVerify _ (verifyFail ()) (.drop (verifySelector (ok.next σ h g)))))

def verify {cd : CallData} {s : R} (ok : Own cd s) : Command.Verify ops spec Safe transfer ⟨⟩ s := by
  refine .perform {px := ⟨_,⟨ok.tok⟩⟩,sep := PRSA.idRight s,qx := ⟨⟩} (fun _ h => h.down.elim) ?_
  rintro _ t ⟨u,σ,_,⟨h⟩,⟨g⟩⟩
  exact .muTilde (.cut (casesVerify _ (.drop (verifyValue (ok.next σ h g))) (verifyFail ())))

def verifyFramed {cd : CallData} {s f t : R} (ok : Own cd s) (σ : PRSA.Sep s f t) :
    Command.Verify ops spec (Framed Safe f) transfer ⟨⟩ t :=
  (verify ok).frameIn σ

/-! ## Finite outcomes of dispatch and balance checks -/

def before (cd : CallData) (p : Cells) : R := (some (cd,[]),p)
def afterEvent (cd : CallData) (p : Cells) : R := (some (cd,[eventLog cd]),p)

theorem loadStep {s : R} {x v : Nat} (h : s.2 (wrap256 x) = some v) :
    machine (⟨.load,x⟩,s) = .inr (v,s) := by
  change Sum.map Sum.inl (fun y => (y.1,s.1,y.2))
    (Heap.loadOut (s.2 (wrap256 x)) s.2) = _
  rw [h]
  rfl

theorem storeStep {s : R} {x v : Nat} (h : s.2 (wrap256 x) = some v) (y : Nat) :
    machine (⟨.store,(x,y)⟩,s) = .inr ((),s.1,s.2.set (wrap256 x) (wrap256 y)) := by
  change Sum.map Sum.inl (fun a => (a.1,s.1,a.2))
    (Heap.storeOut (s.2 (wrap256 x)) (s.2.set (wrap256 x) (wrap256 y))) = _
  rw [h]
  rfl

abbrev Result := Out R Stop (ExitVal V Done)
abbrev Checked := Out R Stop (ExitVal V Notify)
abbrev rollback {X : Type} : Out R Stop X := .inl (.inr ())
abbrev accepted (cd : CallData) (p : Cells) : Checked := .inr (.inl (),before cd p)
def minus (a c : Nat) := wrap256 (wordMod + wrap256 a - wrap256 c)
def nextCells (cd : CallData) (p : Cells) (a b : Nat) : Cells :=
  (p.set (src cd) (minus a (amount cd))).set (dst cd) (wrap256 (b + amount cd))

theorem stableSrc (cd : CallData) : wrap256 (src cd) = src cd := wrap256_idempotent _
theorem stableDst (cd : CallData) : wrap256 (dst cd) = dst cd := wrap256_idempotent _

def writesPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    writes.eval model ⟨wrap256 (b + amount cd),dst cd,a,src cd,amount cd,⟨⟩⟩ (before cd p)
      (accepted cd (nextCells cd p a b)) := by
  let v := minus a (amount cd)
  let q := p.set (src cd) v
  let y := wrap256 (b + amount cd)
  have own : Cell q (dst cd) := by
    by_cases h : dst cd = src cd
    · exact ⟨v,⟨(congrArg q h).trans (PMap.set_same _ _ _)⟩⟩
    · exact ⟨b,⟨(PMap.set_other p h v).trans hb⟩⟩
  have s₁ : machine (⟨.store,(src cd,v)⟩,before cd p) = .inr ((),before cd q) := by
    have h := storeStep (s := before cd p) (x := src cd) ((congrArg p (stableSrc cd)).trans ha) v
    rw [stableSrc,show wrap256 v = v from wrap256_idempotent _] at h
    exact h
  have s₂ : machine (⟨.store,(dst cd,y)⟩,before cd q) =
      .inr ((),before cd (nextCells cd p a b)) := by
    have h := storeStep (s := before cd q) (x := dst cd)
      ((congrArg q (stableDst cd)).trans own.2.down) y
    rw [stableDst,show wrap256 y = y from wrap256_idempotent _] at h
    exact h
  change resume (fun _ => fun s => resume (fun _ => notify.eval model ⟨⟩)
    (machine (⟨.store,(dst cd,y)⟩,s))) (machine (⟨.store,(src cd,v)⟩,before cd p)) _
  rw [s₁]
  change resume (fun _ => notify.eval model ⟨⟩) (machine (⟨.store,(dst cd,y)⟩,before cd q)) _
  rw [s₂]
  exact ⟨⟨rfl⟩⟩

def paid (cd : CallData) (p : Cells) (a b : Nat) : Checked :=
  if wrap256 (b + amount cd) < wrap256 b then rollback
  else accepted cd (nextCells cd p a b)

def creditPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    credit.eval model ⟨b,dst cd,a,src cd,amount cd,⟨⟩⟩ (before cd p) (paid cd p a b) := by
  let y := wrap256 (b + amount cd)
  let ρ : Env V [W,W,W,W,W] := ⟨y,dst cd,a,src cd,amount cd,⟨⟩⟩
  change (Consumer.caseSum (.drop writes) (.left (.left (.left (.left (.left .nil))))) reject).eval
    model ρ (flag (decide (wrap256 y < wrap256 b))) _ _
  rw [show wrap256 y = y from wrap256_idempotent _]
  unfold paid
  by_cases h : wrap256 (b + amount cd) < wrap256 b
  · rw [if_pos h, decide_eq_true (show y < _ from h)]
    exact ⟨⟨rfl⟩⟩
  · rw [if_neg h, decide_eq_false (show ¬ y < _ from h)]
    exact writesPath ha hb

def recipientPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    recipient.eval model ⟨a,src cd,recipientId cd,amount cd,⟨⟩⟩ (before cd p) (paid cd p a b) := by
  change resume (fun b => credit.eval model ⟨b,dst cd,a,src cd,amount cd,⟨⟩⟩)
    (machine (⟨.load,dst cd⟩,before cd p)) _
  rw [loadStep (s := before cd p) (x := dst cd) ((congrArg p (stableDst cd)).trans hb)]
  exact creditPath ha hb

/-- Approval distinguishes arithmetic failure and the self-transfer path. -/
def approved (cd : CallData) (p : Cells) (a b : Nat) : Checked :=
  if wrap256 a < amount cd then rollback
  else if sender cd = recipientId cd then accepted cd p
  else paid cd p a b

def debitPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    debit.eval model ⟨a,src cd,sender cd,recipientId cd,amount cd,⟨⟩⟩
      (before cd p) (approved cd p a b) := by
  have h₁ : wrap256 (amount cd) = amount cd := wrap256_idempotent _
  have h₂ : wrap256 (sender cd) = sender cd := wrap256_idempotent _
  have h₃ : wrap256 (recipientId cd) = recipientId cd := wrap256_idempotent _
  unfold debit approved
  dsimp only [Command.eval]
  change Consumer.eval model (A := Bit) (D := Notify) _ _ (flag (decide (wrap256 a < wrap256 (amount cd)))) _ _
  rw [h₁]
  by_cases poor : wrap256 a < amount cd
  · rw [if_pos poor,decide_eq_true poor]
    exact ⟨⟨rfl⟩⟩
  rw [if_neg poor,decide_eq_false poor]
  change (Consumer.caseSum (.drop recipient) (.left (.left (.left (.left .nil)))) (.drop notify)).eval
    model ⟨a,src cd,recipientId cd,amount cd,⟨⟩⟩
    (flag (decide (wrap256 (sender cd) = wrap256 (recipientId cd)))) _ _
  rw [h₂,h₃]
  by_cases self : sender cd = recipientId cd
  · rw [if_pos self,decide_eq_true self]
    exact ⟨⟨rfl⟩⟩
  · rw [if_neg self,decide_eq_false self]
    exact recipientPath ha hb

def balancesPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    balances.eval model ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩
      (before cd p) (approved cd p a b) := by
  change resume (fun a => debit.eval model ⟨a,src cd,sender cd,recipientId cd,amount cd,⟨⟩⟩)
    (machine (⟨.load,src cd⟩,before cd p)) _
  rw [loadStep (s := before cd p) (x := src cd) ((congrArg p (stableSrc cd)).trans ha)]
  exact debitPath ha hb

def answer (cd : CallData) (p : Cells) : Result := .inr (.inl (1 : Nat),afterEvent cd p)

def finish (cd : CallData) : Checked → Result
  | .inl err => .inl err
  | .inr (_,s) => answer cd s.2

theorem bodySteps (cd : CallData) (p : Cells) (out : Result) :
    commit.eval model ⟨recipientId cd,amount cd,⟨⟩⟩ (before cd p) out =
    (Relational.bind (balances.eval model ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩)
       (Sum.elim (event.eval model ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩) ret) (before cd p) out) := (rfl)

abbrev tailRun (cd : CallData) (mid : Checked) :=
  resume (Sum.elim (event.eval model ⟨sender cd,recipientId cd,amount cd,⟨⟩⟩) ret) mid (finish cd mid)

def sentLog (cd : CallData) (p : Cells) : tailRun cd (accepted cd p) := ⟨⟨rfl⟩⟩
def refused (cd : CallData) : tailRun cd rollback := ⟨⟨rfl⟩⟩

def paidTail (cd : CallData) (p : Cells) (a b : Nat) : tailRun cd (approved cd p a b) := by
  unfold approved paid
  split
  · exact refused cd
  split
  · exact sentLog cd p
  split
  · exact refused cd
  · exact sentLog cd _

theorem commitPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    Nonempty (commit.eval model ⟨recipientId cd,amount cd,⟨⟩⟩ (before cd p) (finish cd (approved cd p a b))) :=
  ⟨Eq.mpr (bodySteps cd p (finish cd (approved cd p a b)))
    ⟨approved cd p a b,balancesPath (cd := cd) (p := p) ha hb,paidTail cd p a b⟩⟩

def checkedAddress (cd : CallData) (p : Cells) (a b : Nat) : Result :=
  if recipientId cd < 2^160 then finish cd (approved cd p a b) else rollback

theorem bodyPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    Nonempty (body.eval model ⟨⟩ (before cd p) (checkedAddress cd p a b)) := by
  change Nonempty ((Consumer.caseSum reject (.right (.right .nil)) (.drop commit)).eval
    model ⟨recipientId cd,amount cd,⟨⟩⟩ (flag (decide (wrap256 (recipientId cd) < 2^160))) _ _)
  rw [show wrap256 (recipientId cd) = recipientId cd from wrap256_idempotent _]
  unfold checkedAddress
  by_cases ok : recipientId cd < 2^160
  · rw [if_pos ok,decide_eq_true ok]
    exact commitPath ha hb
  · rw [if_neg ok,decide_eq_false ok]
    exact ⟨⟨⟨rfl⟩⟩⟩

theorem dispatchSteps (cd : CallData) (p : Cells) (out : Result) :
    bySelector.eval model ⟨⟩ (before cd p) out =
      (Consumer.caseSum reject .nil (.drop body)).eval model ⟨⟩
        (Producer.evalVal V (@ops) dispatch (show Env V [W] from ⟨wrap256 (cd.word 0),⟨⟩⟩)) (before cd p) out := (rfl)

theorem selectorPath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    Nonempty (bySelector.eval model ⟨⟩ (before cd p)
      (if wrap256 (cd.word 0) / 2^224 = selector then checkedAddress cd p a b else rollback)) := by
  rw [dispatchSteps]
  let n := wrap256 (cd.word 0)
  change Nonempty ((Consumer.caseSum reject .nil (.drop body)).eval model ⟨⟩
    (flag (decide (wrap256 (wrap256 n / 2^224) = selector))) _ _)
  have bound : n / 2^224 ≤ n := by
    have le := Nat.mul_le_mul_right (n / 2^224) (by decide : 1 ≤ 2^224)
    rw [Nat.one_mul] at le
    exact Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq (divMod n (2^224) (by decide)).symm))
  rw [show wrap256 n = n from wrap256_idempotent _,wrap256_of_lt
    (Nat.lt_of_le_of_lt bound (Nat.mod_lt _ (by decide : 0 < wordMod)))]
  by_cases ok : wrap256 (cd.word 0) / 2^224 = selector
  · rw [if_pos ok,decide_eq_true (show n / 2^224 = selector from ok)]
    exact bodyPath ha hb
  · rw [if_neg ok,decide_eq_false (show n / 2^224 ≠ selector from ok)]
    exact ⟨⟨⟨rfl⟩⟩⟩

def dispatched (cd : CallData) (p : Cells) (a b : Nat) : Result :=
  if wrap256 (cd.word 0) / 2^224 = selector then checkedAddress cd p a b else rollback

theorem valuePath {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    Nonempty (nonpayable.eval model ⟨⟩ (before cd p)
      (if wrap256 cd.callvalue = 0 then dispatched cd p a b else rollback)) := by
  change Nonempty ((Consumer.caseSum reject .nil (.drop bySelector)).eval
    model ⟨⟩ (flag (decide (wrap256 (wrap256 cd.callvalue) = 0))) _ _)
  rw [wrap256_idempotent]
  by_cases ok : wrap256 cd.callvalue = 0
  · rw [if_pos ok,decide_eq_true ok]
    exact selectorPath ha hb
  · rw [if_neg ok,decide_eq_false ok]
    exact ⟨⟨⟨rfl⟩⟩⟩

theorem path {cd : CallData} {p : Cells} {a b : Nat}
    (ha : p (src cd) = some a) (hb : p (dst cd) = some b) :
    Nonempty (transfer.eval model ⟨⟩ (before cd p)
      (if wrap256 cd.size < 68 then rollback
       else if wrap256 cd.callvalue = 0 then dispatched cd p a b else rollback)) := by
  change Nonempty ((Consumer.caseSum (.drop nonpayable) .nil reject).eval
    model ⟨⟩ (flag (decide (wrap256 (wrap256 cd.size) < 68))) _ _)
  rw [wrap256_idempotent]
  by_cases short : wrap256 cd.size < 68
  · rw [if_pos short,decide_eq_true short]
    exact ⟨⟨⟨rfl⟩⟩⟩
  · rw [if_neg short,decide_eq_false short]
    exact valuePath ha hb

end Sonatina.Examples.Erc20
