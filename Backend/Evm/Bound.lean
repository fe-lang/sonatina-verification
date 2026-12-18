import Backend.Evm.Typed

/-!
# Stack envelopes for direct callee code

Each placement determines a set of active configurations. A configuration
can leave this set only at a declared fall-through height or via an imported
label. The condition on the intermediate JUMP instruction also checks the
address pushed by its predecessor. Linking closes the invariants on the two
sides simultaneously, including backward edges.
-/

set_option autoImplicit false

namespace Sonatina.Typed
open Prelude Sonatina.Binding

set_option backward.match.sparseCases false in
/-- Direct control flow and no inspection of the enclosing code image. -/
def Fragment.directSafe : {pre : Nat} → {post : Option Nat} → {K : LabelIntf Nat} →
    Fragment pre post K → Bool
  | _, _, _, .seq x _ y | _, _, _, .block x _ y => x.directSafe && y.directSafe
  | _, _, _, .jumpDyn | _, _, _, .callJump .. | _, _, _, .codecopy
  | _, _, _, .codesize | _, _, _, .shift .. => false
  | _, _, _, _ => true

namespace Envelope
variable {code : List Opcode} {lo hi peak mid peak' h pre : Nat} {post q : Option Nat}
  {X Y K : LabelIntf Nat} {m m' : Machine} {cd : CallData}

private def Start (pc h : Nat) (m : Machine) : Prop := m.pc = pc ∧ m.stack.length = h
private def EndAt (pc : Nat) (post : Option Nat) (m : Machine) : Prop :=
  m.pc = pc ∧ post = some m.stack.length

private def Target (code : List Opcode) (P : Machine → Prop) (h a : Nat) : Prop :=
  ∀ m : Machine, jumpTarget code a = some m.pc → m.stack.length = h → P m

private theorem targets_mono {xs : List Nat} {x : Addresses xs} {P Q : Machine → Prop}
    (e : ∀ m, P m → Q m) (t : AllHolds (Target code P) x) :
    AllHolds (Target code Q) x :=
  AllHolds.imp _ _ (fun _ _ g m hit len => e m (g m hit len)) t

private def Inside (code : List Opcode) (lo hi peak : Nat) (m : Machine) : Prop :=
  m.stack.length ≤ peak ∧ lo ≤ m.pc ∧ m.pc < hi ∧
    nth? code m.pc ≠ some .codecopy ∧ nth? code m.pc ≠ some .codesize

private def Region (code : List Opcode) (lo hi pre : Nat) (post : Option Nat) (peak : Nat)
    {xs ys : List Nat} (ex : Addresses xs) (im : Addresses ys) : Prop :=
  ∃ P : Machine → Prop,
    lo ≤ hi ∧
    (∀ m, P m → Inside code lo hi peak m) ∧
    (∀ m, Start lo pre m → P m ∨ EndAt hi post m) ∧
    AllHolds (Target code P) ex ∧
    ∀ Q : Machine → Prop, (∀ m, P m → Q m) → (∀ m, EndAt hi post m → Q m) →
      AllHolds (Target code Q) im → ∀ {cd m m'}, P m → m.step cd code = some (.next m') → Q m'

private theorem leBoth (a b : Nat) : a ≤ Nat.max a b ∧ b ≤ Nat.max a b := by
  change a ≤ (if a ≤ b then b else a) ∧ b ≤ (if a ≤ b then b else a)
  split
  · exact ⟨by assumption,Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _,Nat.le_of_not_le (by assumption)⟩

private theorem link {l : Addresses X.exp} {r : Addresses Y.exp}
    {i : Addresses K.imp} {e : Addresses K.exp} {b : Comp X Y K}
    (eq : e = b.exports l r)
    (join : ∀ k, q = some k → k = h)
    (x : Region code lo mid pre q peak l (b.imports l r i).1)
    (y : Region code mid hi h post peak' r (b.imports l r i).2) :
    Region code lo hi pre post (Nat.max peak peak') e i := by
  obtain ⟨L,xy,il,sl,el,tl⟩ := x
  obtain ⟨R,yz,ir,sr,er,tr⟩ := y
  let U := fun m => L m ∨ R m
  have l' : AllHolds (Target code U) l := targets_mono (fun _ p => .inl p) el
  have r' : AllHolds (Target code U) r := targets_mono (fun _ p => .inr p) er
  refine ⟨U,Nat.le_trans xy yz,?_,?_,eq.symm ▸ b.exports_ok (Target code U) l r l' r',?_⟩
  · intro m live
    rcases live with x | y
    · obtain ⟨stack,a,z,t⟩ := il m x
      exact ⟨Nat.le_trans stack (leBoth _ _).1,a,Nat.lt_of_lt_of_le z yz,t⟩
    · obtain ⟨stack,a,z,t⟩ := ir m y
      exact ⟨Nat.le_trans stack (leBoth _ _).2,Nat.le_trans xy a,z,t⟩
  · intro m entry
    rcases sl m entry with x | x
    · exact .inl (.inl x)
    rcases sr m ⟨x.1,join _ x.2⟩ with y | y
    · exact .inl (.inr y)
    exact .inr y
  · intro Q own endAt imports cd m m' p step
    have v := b.imports_ok (Target code Q) l r i (targets_mono own l') (targets_mono own r') imports
    rcases p with p | p
    · refine tl Q (fun z a => own z (.inl a)) ?_ v.1 p step
      intro z a
      rcases sr z ⟨a.1,join _ a.2⟩ with y | y
      · exact own z (.inr y)
      exact endAt z y
    exact tr Q (fun z a => own z (.inr a)) endAt v.2 p step

private theorem exec {o : Opcode} (op : nth? code m.pc = some o)
    (step : m.step cd code = some (.next m')) : m.exec cd code o = some (.next m') := by
  obtain ⟨_,_,n,e,b⟩ := Machine.step_eq_some step
  cases Option.some.inj (n.symm.trans op)
  cases (Machine.bounded_next b).1
  exact e

private theorem label {xs ys : List Nat} {x : Addresses xs} {i : Addresses ys}
    (hit : jumpTarget code (offset code lo) = some lo)
    (op : nth? code lo = some .jumpdest) (le : h ≤ peak)
    (y : Region code (lo+1) hi h post peak x i) :
    Region code lo hi h post peak (xs := h :: xs) (offset code lo,x) i := by
  obtain ⟨P,range,safe,entry,exports,step⟩ := y
  refine ⟨fun m => Start lo h m ∨ P m,Nat.le_trans (Nat.le_succ _) range,?_,
    fun _ x => .inl (.inl x),⟨?_,targets_mono (fun _ p => .inr p) exports⟩,?_⟩
  · rintro m (a | p)
    · rw [Inside,a.1,a.2,op]
      exact ⟨le,Nat.le_refl _,range,(by intro eq; cases eq),(by intro eq; cases eq)⟩
    obtain ⟨b,l,r⟩ := safe _ p
    exact ⟨b,Nat.le_trans (Nat.le_succ _) l,r⟩
  · intro m eq e
    exact .inl ⟨Option.some.inj (eq.symm.trans hit),e⟩
  · intro Q own endAt imports cd m m' live s
    rcases live with a | p
    · have e := exec (a.1.symm ▸ op : nth? code m.pc = some .jumpdest) s
      cases e
      rcases entry ({m with pc := m.pc+1}) ⟨congrArg Nat.succ a.1,a.2⟩ with v | v
      · exact own _ (.inr v)
      exact endAt _ v
    exact step Q (fun z x => own z (.inr x)) endAt imports p s

private theorem empty {xs : List Nat} (i : Addresses xs) (eq : lo = hi) :
    Region code lo hi pre (some pre) peak (xs := []) ⟨⟩ i :=
  ⟨fun _ => False,Nat.le_of_eq eq,fun _ => False.elim,
    fun _ p => .inr ⟨p.1.trans eq,congrArg some p.2.symm⟩,True.intro,
    fun _ _ _ _ {_ _ _} v => False.elim v⟩

private theorem single {o : Opcode} {xs ys : List Nat}
    {x : Addresses xs} {i : Addresses ys}
    (exported : AllHolds (Target code (Start lo pre)) x)
    (op : nth? code lo = some o)
    (ok : o ≠ .codecopy ∧ o ≠ .codesize)
    (endPc : hi = lo + 1) (le : pre ≤ peak)
    (next : ∀ {cd m m'}, m.stack.length = pre → Machine.exec cd code m o = some (.next m') →
      m'.pc = m.pc+1 ∧ post = some m'.stack.length) :
    Region code lo hi pre post peak x i := by
  cases endPc
  refine ⟨Start lo pre, Nat.le_succ _,?_,fun _ => Or.inl,exported,?_⟩
  · intro m a
    rw [Inside,a.1,a.2,op]
    exact ⟨le,Nat.le_refl _,Nat.lt_succ_self _,fun eq => ok.1 (Option.some.inj eq),
      fun eq => ok.2 (Option.some.inj eq)⟩
  · intro Q _ endAt _ cd m m' live step
    have a := next live.2 (exec (live.1.symm ▸ op : nth? code m.pc = some o) step)
    exact endAt _ ⟨a.1.trans (congrArg Nat.succ live.1),a.2⟩

private theorem plain {o : Opcode} {f : Fragment pre post ⟨[],[]⟩}
    (p : Placed f code lo hi ⟨⟩) (op : Single f o peak)
    (ok : o ≠ .codecopy ∧ o ≠ .codesize)
    (next : ∀ {cd} {m m' : Machine}, m.stack.length = pre → Machine.exec cd code m o = some (.next m') →
      m'.pc = m.pc+1 ∧ post = some m'.stack.length) :
    Region code lo hi pre post f.maxStack (f.exportsAt code lo) (ys := []) ⟨⟩ :=
  single True.intro (p.op op).1 ok (p.op op).2.1 f.entry_le_maxStack next

private theorem branch {o : Opcode} {w : Fin 32} {a : Nat}
    (push : nth? code lo = some (.push w a))
    (op : nth? code (lo+1) = some o)
    (ok : o ≠ .codecopy ∧ o ≠ .codesize)
    (fits : a < 256 ^ (w.val + 1))
    (last : hi = lo + 2)
    (next : ∀ {cd} {m m' : Machine} {s : List Nat}, m.stack = a :: s → s.length = pre →
      Machine.exec cd code m o = some (.next m') →
      (jumpTarget code a = some m'.pc ∧ m'.stack.length = h) ∨
      (m'.pc = m.pc+1 ∧ post = some m'.stack.length)) :
    Region code lo hi pre post (pre+1) (xs := []) (ys := [h]) ⟨⟩ (a,⟨⟩) := by
  cases last
  let second := fun m : Machine =>
    m.pc = lo+1 ∧ ∃ s : List Nat, m.stack = a :: s ∧ s.length = pre
  refine ⟨fun m => Start lo pre m ∨ second m,Nat.le_add_right _ _,?_,
    fun _ live => .inl (.inl live),True.intro,?_⟩
  · rintro m (live | ⟨atJ,s,e,len⟩)
    · rw [Inside,live.1,live.2,push]
      exact ⟨Nat.le_succ _,Nat.le_refl _,Nat.le_succ _,(by intro eq; cases eq),(by intro eq; cases eq)⟩
    · rw [Inside,atJ,e,List.length_cons,len,op]
      exact ⟨Nat.le_refl _,Nat.le_succ _,Nat.lt_succ_self _,fun eq => ok.1 (Option.some.inj eq),
        fun eq => ok.2 (Option.some.inj eq)⟩
  · intro Q own endAt imports cd m m' live step
    rcases live with live | ⟨atJ,s,e,len⟩
    · have val := exec (live.1.symm ▸ push : nth? code m.pc = some (.push w a)) step
      change some (Step.next ⟨m.pc+1,(a % 256 ^ (w.val + 1)) :: m.stack,m.world⟩) = _ at val
      rw [immediate_exact fits] at val
      cases val
      exact own _ (.inr ⟨congrArg Nat.succ live.1,_,rfl,live.2⟩)
    rcases next e len (exec (atJ.symm ▸ op : nth? code m.pc = some o) step) with t | t
    · exact imports.1 _ t.1 t.2
    exact endAt _ ⟨t.1.trans (congrArg Nat.succ atJ),t.2⟩

private theorem plainHeight (op : PlainOp)
    (hs : m.stack.length = h + op.pops) (e : m.exec cd code (.plain op) = some (.next m')) :
    m'.pc = m.pc+1 ∧ some (h + op.pushes) = some m'.stack.length := by
  rw [Machine.exec] at e
  unfold PlainOp.eval at e
  unfold PlainOp.pops at hs
  unfold PlainOp.pushes
  cases ht : op.table.action <;> rw [ht] at e hs
  · cases e
    exact ⟨rfl,congrArg (fun n => some (n+1)) hs.symm⟩
  · cases hx : m.stack <;> rw [hx] at e hs <;> cases e
    exact ⟨rfl,congrArg some hs.symm⟩
  · cases hx : m.stack with
    | nil => rw [hx] at e; cases e
    | cons _ t =>
      cases ht : t <;> rw [hx,ht] at e hs <;> cases e
      exact ⟨rfl,congrArg some (Nat.succ.inj hs).symm⟩
  · cases hx : m.stack <;> rw [hx] at e hs <;> cases e
    exact ⟨rfl,congrArg some (Nat.succ.inj hs).symm⟩

private theorem hostHeight (op : HostOp)
    (hs : m.stack.length = h + op.pops) (e : m.exec cd code (.host op) = some (.next m')) :
    m'.pc = m.pc+1 ∧ some (h + op.pushes) = some m'.stack.length := by
  rw [Machine.exec] at e
  unfold Machine.interact at e
  split at e <;> try cases e
  all_goals
    rename_i a
    try rw [a] at hs
    try split at e <;> try cases e
    cases src : m.world.session <;> rw [src] at e <;> cases e
    repeat have hs := Nat.succ.inj hs
    first
    | exact ⟨rfl,congrArg (fun n => some (n+1)) hs.symm⟩
    | exact ⟨rfl,congrArg some hs.symm⟩

private theorem setLength (s : List Nat) (i v : Nat) : (s.set i v).length = s.length := by
  induction s generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (ih n)

private theorem exchangeLen {s t : List Nat} {i : Nat} (e : exchange s i = some t) :
    s.length = t.length := by
  cases s with
  | nil => cases e
  | cons a s =>
    change (nth? s i).map (fun v => v :: s.set i a) = some t at e
    cases j : nth? s i <;> rw [j] at e <;> cases e
    rw [List.length_cons,List.length_cons,setLength]

private theorem addSub (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ n ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih

private theorem kept {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> cases h
  exact ⟨rfl,rfl⟩

private theorem region {f : Fragment pre post K} {i : Addresses K.imp}
    (p : Placed f code lo hi i) (safe : f.directSafe = true) :
    Region code lo hi pre post f.maxStack (f.exportsAt code lo) i := by
  induction f generalizing lo hi with
  | shift | jumpDyn | callJump | codecopy | codesize => cases safe
  | seq x b y left right =>
    obtain ⟨a,z⟩ := kept safe
    obtain ⟨mid,e,u,v⟩ := p.seq
    rw [(x.seq_cost b y).2]
    exact link (b := b) e (fun _ h => (Option.some.inj h).symm) (left u a) (right v z)
  | block x b y left right =>
    obtain ⟨a,z⟩ := kept safe
    obtain ⟨mid,addr,d,e,u,v⟩ := p.block
    rw [(x.block_cost b y).2]
    exact link (q := none) (b := b) e (fun _ h => nomatch h) (left u a)
      (label addr d y.entry_le_maxStack (right v z))
  | skip => exact empty i p.skip
  | reserve j => exact empty i p.reserve
  | jumpdest =>
    obtain ⟨hit,d,t,_⟩ := p.dest
    exact single ⟨fun _ e l => ⟨Option.some.inj (e.symm.trans hit),l⟩,True.intro⟩ d
      ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ t (Nat.le_refl _) (by
        intro cd m n len e
        cases e
        exact ⟨rfl,congrArg some len.symm⟩)
  | jump w =>
    obtain ⟨push,j,fit,_,last⟩ := p.jump
    refine branch push j ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ fit last ?_
    intro cd m m' s e len step
    obtain ⟨a,t,k,es,h,eq⟩ := Machine.jump_eq_some step
    rw [e] at es
    cases es
    cases eq
    exact .inl ⟨h,len⟩
  | jumpi w =>
    obtain ⟨push,j,fit,_,last⟩ := p.jumpi
    refine branch push j ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ fit last ?_
    intro cd m m' s e len step
    obtain ⟨a,b,t,es,h⟩ := Machine.jumpi_eq_some step
    rw [e] at es
    cases es
    rcases h with ⟨_,eq⟩ | ⟨_,_,hit,eq⟩ <;> cases eq
    · exact .inr ⟨rfl,congrArg some (Nat.succ.inj len).symm⟩
    exact .inl ⟨hit,Nat.succ.inj len⟩
  | pushLabel w target =>
    obtain ⟨op,_,_,endPc⟩ := p.pushLabel
    refine single True.intro op ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩
      endPc (Nat.le_succ _) ?_
    intro cd m m' len e
    cases e
    exact ⟨rfl,congrArg (fun n => some (n + 1)) len.symm⟩
  | host op =>
    exact plain p (.host op) ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ (hostHeight op)
  | plain op =>
    exact plain p (.plain op) ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ (plainHeight op)
  | @push0 h | @push h | @pushSymbol h | @selfbalance h =>
    refine plain p (peak := h+1) (o := _) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    cases step
    exact ⟨rfl,congrArg (fun n => some (n + 1)) len.symm⟩
  | @dup h n _ =>
    refine plain p (peak := h+1) (o := .dup n) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    rw [Machine.exec] at step
    cases e : nth? m.stack n.val <;> rw [e] at step <;> cases step
    exact ⟨rfl,congrArg (fun n => some (n + 1)) len.symm⟩
  | @swap h n _ =>
    refine plain p (peak := h) (o := .swap n) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    rw [Machine.exec] at step
    cases e : exchange m.stack n.val <;> rw [e] at step <;> cases step
    exact ⟨rfl,congrArg some (len.symm.trans (exchangeLen e))⟩
  | @log h n =>
    refine plain p (Single.log n) ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    rw [Machine.exec] at step
    split at step
    · rename_i eq
      rw [eq] at len
      split at step <;> cases step
      refine ⟨rfl,congrArg some ?_⟩
      change h = List.length (List.drop _ _)
      rw [List.length_drop,Nat.succ.inj (Nat.succ.inj len),addSub]
    · cases step
    · cases step
  | @sload h | @mload h | @tload h =>
    refine plain p (peak := h+1) (o := _) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    cases e : m.stack <;> rw [Machine.exec,e] at step <;> cases step
    rw [e,List.length_cons] at len
    exact ⟨rfl,congrArg some len.symm⟩
  | @exp h | @keccak256 h =>
    refine plain p (peak := h+2) (o := _) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    rw [Machine.exec] at step
    split at step <;> cases step
    rename_i eq
    rw [eq,List.length_cons,List.length_cons] at len
    exact ⟨rfl,congrArg some (Nat.succ.inj len).symm⟩
  | @mstore h | @sstore h | @tstore h =>
    refine plain p (peak := h+2) (o := _) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    rw [Machine.exec] at step
    split at step <;> cases step
    rename_i eq
    rw [eq,List.length_cons,List.length_cons] at len
    exact ⟨rfl,congrArg some (Nat.succ.inj (Nat.succ.inj len)).symm⟩
  | @ret h | @revert h =>
    refine plain p (peak := h+2) (o := _) rfl ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ ?_
    intro cd m m' len step
    rw [Machine.exec] at step
    split at step <;> cases step
  | stop => exact plain p Single.stop ⟨(by intro eq; cases eq),(by intro eq; cases eq)⟩ (by
      intro cd m m' len step
      cases step)

end Envelope

/-- The relative peak bounds all reachable stacks. Execution stays inside
the placed fragment and never inspects its enclosing code image. -/
theorem Placed.envelope {pre pc stop g : Nat} {m : Machine} {s : List Nat} {w : World}
    {code : List Opcode} {cd : CallData} {f : Fragment pre none ⟨[], []⟩}
    (p : Placed f code pc stop ⟨⟩) (safe : f.directSafe = true) (hs : s.length = pre)
    (step : Machine.Reaches cd code ⟨pc,s,w⟩ g m) :
    m.stack.length ≤ f.maxStack ∧ pc ≤ m.pc ∧ m.pc < stop ∧
    nth? code m.pc ≠ some .codecopy ∧ nth? code m.pc ≠ some .codesize := by
  obtain ⟨P,_,inside,entry,_,move⟩ := Envelope.region p safe
  have ini : P ⟨pc,s,w⟩ := (entry _ ⟨rfl,hs⟩).elim id (fun y => nomatch y.2)
  suffices ∀ {a b n}, Machine.Reaches cd code a n b → P a → P b from inside _ (this step ini)
  intro a b n path
  induction path with
  | refl => exact id
  | step hs _ ih => exact fun x => ih (move P (fun _ => id) (fun _ y => nomatch y.2) True.intro x hs)

end Sonatina.Typed
