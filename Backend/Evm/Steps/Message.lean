import Backend.Evm.Lower.Progress

/-!
# Scalar messages

The selector occupies the last four bytes of word zero. Arguments follow
from byte 32. The address and value stay above the unconsumed arguments.
Memory word zero doubles as the response window. The callee can leave it
partly untouched, so a short response yields a zero scalar.
-/

set_option autoImplicit false
namespace Sonatina.Typed.Message

inductive Kind where
  | call | staticcall | delegatecall

def Kind.op : Kind → HostOp
  | .call => .call
  | .staticcall => .staticcall
  | .delegatecall => .delegatecall

set_option backward.match.sparseCases false in
def Kind.value (k : Kind) (v : Nat) : Nat :=
  match k with
  | .call => v
  | _ => 0

def payload (sel : Option Nat) (words : List Nat) : Bytes :=
  sel.elim [] (beBytes 4) ++ words.flatMap (beBytes 32)

def reply (cd : CallData) (w : World) (u : Session) (k : Kind) (sel : Option Nat)
    (addr amt : Nat) (words : List Nat) : CallReply :=
  let v := w.view cd
  let g := wrap256 (u.host.query u.index .gas 0 v)
  u.host.invoke (u.index+1) k.op ⟨g,addr % 2^160,k.value amt,payload sel words⟩ v

def result (r : CallReply) (s : List Nat) : List Nat :=
  let size := wrap256 r.data.length
  (if r.success then 1 else 0) :: size :: (if size < 32 then 0 else wrap256 (readBE 32 r.data)) :: s

private def start : Option Nat → Nat
  | none => 32
  | some _ => 28

private def count (sel : Option Nat) (n : Nat) : Nat :=
  (if sel.isSome then 4 else 0) + 32*n

private def write (w : World) (i x : Nat) : World :=
  { w.expand i 32 with memory := memWriteWord w.memory i x }

private def fill (w : World) (i : Nat) : List Nat → World
  | [] => w
  | x :: xs => fill (write w i x) (i+32) xs

private def setup (w : World) (sel : Option Nat) (words : List Nat) : World :=
  fill (write w 0 (sel.getD 0)) 32 words

def dst (w : World) (u : Session) (sel : Option Nat) (words : List Nat) (r : CallReply) : World :=
  (Machine.callWorld (setup w sel words) { u with index := u.index+1 }
    (start sel) (count sel words.length) 0 32 r).expand 0 32

private theorem beforeFill (w : World) (i : Nat) (words : List Nat) {b n : Nat} (e : b+n ≤ i) :
    memReadBytes (fill w i words).memory b n = memReadBytes w.memory b n := by
  induction words generalizing w i with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (write w i x) _ (Nat.le_trans e (Nat.le_add_right i 32))).trans
      (memReadBytes_disjoint w.memory i (beBytes 32 x) b n (.inl e))

private theorem readAppend (m : Memory) (i n k : Nat) :
    memReadBytes m i (n+k) = memReadBytes m i n ++ memReadBytes m (i+n) k := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,← Nat.add_assoc i n 1,Nat.add_right_comm i n 1]
    exact congrArg (List.cons (m i)) (ih (i+1))

private theorem readFill (w : World) (i : Nat) (words : List Nat) :
    memReadBytes (fill w i words).memory i (32*words.length) = words.flatMap (beBytes 32) := by
  induction words generalizing w i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,readAppend,fill,beforeFill _ _ _ (Nat.le_refl _),
      ih]
    exact congrArg (· ++ xs.flatMap (beBytes 32)) (memReadBytes_writeWord w.memory i x)

private theorem prepared (w : World) (sel : Option Nat) (words : List Nat) :
    memReadBytes (setup w sel words).memory (start sel) (count sel words.length) = payload sel words := by
  cases sel with
  | none =>
    change memReadBytes _ 32 (0 + 32*words.length) = _
    rw [Nat.zero_add]; exact readFill _ _ words
  | some sel =>
    change memReadBytes (fill (write w 0 sel) 32 words).memory 28 (4 + 32*words.length) = _
    rw [readAppend,beforeFill _ 32 _ (b := 28) (n := 4) (Nat.le_refl _),readFill]; rfl

private theorem fill_frame (w : World) (i : Nat) (words : List Nat) (cd : CallData) :
    (fill w i words).session = w.session ∧ (fill w i words).view cd = w.view cd ∧
    (fill w i words).logs = w.logs := by
  induction words generalizing w i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih => exact ih (write w i x) (i+32)

theorem dst_logs (w : World) (u : Session) (sel : Option Nat) (words : List Nat) (r : CallReply) :
    (dst w u sel words r).logs = w.logs :=
  (fill_frame (write w 0 (sel.getD 0)) 32 words (CallData.ofWords 0 0 [])).2.2

private def swap1 {h : Nat} : Closed (h+2) (h+2) :=
  .swap ⟨0,by decide⟩ (Nat.succ_lt_succ (Nat.succ_pos _))

private def swap2 {h : Nat} : Closed (h+3) (h+3) :=
  .swap ⟨1,by decide⟩ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))

private def args (h i : Nat) : (n : Nat) → Closed (h+n+2) (h+2)
  | 0 => .skip
  | n+1 =>
    .before swap1 <| .before swap2 <| .before (.push ⟨1,by decide⟩ i) <|
      .before .mstore (args h (i+32) n)

private def prepare (sel : Option Nat) (n h : Nat) : Closed (h+n+2) (h+2) :=
  .before (.push ⟨3,by decide⟩ (sel.getD 0)) <|
    .before .push0 <| .before .mstore (args h 32 n)

private def insert (h i : Nat) : Closed (h+2) (h+3) :=
  .before (.push ⟨1,by decide⟩ i) (.before swap2 swap1)

private def params (sel : Option Nat) (n h : Nat) : Closed (h+2) (h+6) :=
  .before (insert _ 32) <| .before (insert _ 0) <|
    .before (insert _ (count sel n)) (insert _ (start sel))

private def invoke (h : Nat) : Kind → Closed (h+6) (h+1)
  | .call => .before (.host .gas) (.host .call)
  | .staticcall => .before swap1 <| .before .pop <| .before (.host .gas) (.host .staticcall)
  | .delegatecall => .before swap1 <| .before .pop <| .before (.host .gas) (.host .delegatecall)

private def response (h : Nat) : Closed (h+1) (h+3) :=
  .before (.host .returndatasize) <| .before .push0 <| .before .mload <|
  .before (.push ⟨0,by decide⟩ 32) <|
  .before (.dup ⟨2,by decide⟩ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))) <|
  .before (.plain .lt) <| .before .iszero <| .before .mul swap2

def code (k : Kind) (sel : Option Nat) (n h : Nat) : Closed (h+n+2) (h+3) :=
  .before (prepare sel n h) <| .before (params sel n h) <| .before (invoke h k) (response h)

variable {P : Access → Prop} {cd : CallData} {u : Session} {w w' w'' : World}
  {s t v : List Nat} {h i n x y z : Nat}

private structure Run (f : Closed h i) (cd : CallData) (P : Access → Prop)
    (s : List Nat) (w : World) (t : List Nat) (w' : World) : Prop where
  toRuns : RunsWith f cd P s w t w' none

private theorem relax {f : Closed h i} {g : Option Nat}
    (a : RunsWith f cd P s w t w' g) : Run f cd P s w t w' := by
  constructor
  intro _ _ _ p
  obtain ⟨k,_,r⟩ := a p
  exact ⟨k,True.intro,r⟩

private theorem cat {f : Closed h i} {q : Closed i n}
    (a : Run f cd P s w t w') (b : Run q cd P t w' v w'') :
    Run (f.before q) cd P s w v w'' := ⟨RunsWith.then a.toRuns b.toRuns⟩

private theorem localRun {f : Closed h i} {g}
    (a : Runs f cd s t g) : Run f cd P s w t w :=
  relax (a.withWorld _)

private theorem runSwap2 (hs : s.length = h) :
    Run (swap2 (h := h)) cd P (x :: y :: z :: s) w (z :: y :: x :: s) w :=
  localRun (Runs.swapAt (n := 1) (by decide) _ (x := x) (y := z) (p := [y]) (s := s) rfl
    (congrArg (·+3) hs))

private theorem push2 (x : Nat) (hs : s.length = h) (small : x < 65536) :
    Run (.push (h := h) ⟨1,by decide⟩ x) cd P s w (x :: s) w := by
  have go : Runs (.push (h := h) ⟨1,by decide⟩ x) cd s (x % 256^(1+1) :: s) 3 := Runs.push _ x hs
  rw [show x % 256^(1+1) = x from immediate_exact (a := x) (w := ⟨1,by decide⟩) (by change x < 256^(1+1); rw [show 256^(1+1) = (65536 : Nat) by decide]; exact small)] at go
  exact localRun go

private theorem stack (words s : List Nat) : (words ++ s).length = s.length + words.length := by
  induction words with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

private theorem runArgs (i addr amt : Nat) (words : List Nat) (hs : s.length = h)
    (space : i + 32*words.length < 65536) :
    Run (args h i words.length) cd P (addr :: amt :: (words ++ s)) w
      (addr :: amt :: s) (fill w i words) := by
  subst h
  induction words generalizing i w with
  | nil =>
    constructor
    intro _ _ _ p
    cases p.skip
    exact ⟨0,True.intro,.refl _⟩
  | cons a l ih =>
    have fit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) space
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm] at space
    have len := stack l s
    refine cat (localRun (Runs.swap (x := addr) (y := amt) (s := a :: (l ++ s)) (congrArg Nat.succ len))) ?_
    refine cat (runSwap2 len) ?_
    refine cat (push2 (s := a :: addr :: amt :: (l ++ s)) i (congrArg (·+3) len) fit) ?_
    exact cat (relax (RunsWith.mstore (s := addr :: amt :: (l ++ s)) (congrArg (·+2) len) w)) (ih _ space)

private theorem runPrepare (sel : Option Nat) (addr amt : Nat) (words : List Nat)
    (space : 32 + 32*words.length < 65536) (fits : sel.getD 0 < 2^32) (hs : s.length = h) :
    Run (prepare sel words.length h) cd P (addr :: amt :: (words ++ s)) w
      (addr :: amt :: s) (setup w sel words) := by
  subst h
  have len := stack words s
  have top : (addr :: amt :: (words ++ s)).length = s.length+words.length+2 := congrArg (·+2) len
  have a : Runs (.push (h := s.length+words.length+2) ⟨3,by decide⟩ (sel.getD 0)) cd _
      ((sel.getD 0) % 256^(3+1) :: addr :: amt :: (words ++ s)) 3 := Runs.push _ _ top
  rw [show sel.getD 0 % 256^(3+1) = sel.getD 0 from immediate_exact (a := sel.getD 0) (w := ⟨3,by decide⟩) (by change sel.getD 0 < 256^(3+1); rw [show 256^(3+1) = (2^32 : Nat) by decide]; exact fits)] at a
  refine cat (localRun a) ?_
  refine cat (localRun (Runs.push0 (s := sel.getD 0 :: addr :: amt :: (words ++ s)) (congrArg Nat.succ top))) ?_
  exact cat (relax (RunsWith.mstore top w)) (runArgs 32 addr amt words rfl space)

private theorem runInsert (x : Nat) (hs : s.length = h) (small : x < 65536) :
    Run (insert h x) cd P (y :: z :: s) w (y :: z :: x :: s) w := by
  refine cat (push2 (s := y :: z :: s) x (congrArg (·+2) hs) small) ?_
  exact cat (runSwap2 hs) (localRun (Runs.swap (s := x :: s) (congrArg Nat.succ hs)))

private theorem runParams (sel : Option Nat) (n : Nat) (hs : s.length = h)
    (space : 32 + 32*n < 65536) :
    Run (params sel n h) cd P (x :: y :: s) w
      (x :: y :: start sel :: count sel n :: 0 :: 32 :: s) w := by
  have small : count sel n < 65536 := by
    refine Nat.lt_of_le_of_lt (Nat.add_le_add_right ?_ _) space
    cases sel
    · exact Nat.zero_le _
    · exact (by decide : 4 ≤ 32)
  refine cat (runInsert 32 hs (by decide)) ?_
  refine cat (runInsert (s := 32 :: s) 0 (congrArg Nat.succ hs) (by decide)) ?_
  exact cat (runInsert (s := 0 :: 32 :: s) _ (congrArg (·+2) hs) small)
    (runInsert (s := count sel n :: 0 :: 32 :: s) (start sel) (congrArg (·+3) hs)
      (by cases sel; exact (by decide : 32 < 65536); exact (by decide : 28 < 65536)))

private def tick (u : Session) := {u with index := u.index+1}

private def meter (u : Session) (w : World) (cd : CallData) :=
  wrap256 (u.host.query u.index .gas 0 (w.view cd))

private theorem takeGas (hs : s.length = h) (active : w.session = some u) (query : P .query) :
    Run (.host (h := h) .gas) cd P s w
      (meter u w cd :: s) { w with session := some (tick u) } := by
  subst h
  refine relax (RunsWith.host .gas rfl rfl (fun _ e => Option.some.inj e ▸ query) ?_)
  intro pc
  dsimp only [Machine.interact]
  rw [active]; rfl

private theorem afterGas (sel : Option Nat) (words : List Nat) (cd : CallData)
    (active : w.session = some u) :
    { setup w sel words with session := some (tick u) }.view cd = w.view cd := by
  have frame : (setup w sel words).session = w.session ∧
      (setup w sel words).view cd = w.view cd ∧ (setup w sel words).logs = w.logs :=
    fill_frame (write w 0 (sel.getD 0)) 32 words cd
  refine Eq.trans ?_ frame.2.1
  unfold World.view
  rw [frame.1,active]; rfl

private theorem meterSetup (sel : Option Nat) (words : List Nat) (cd : CallData) (u : Session) :
    meter u (setup w sel words) cd = meter u w cd := by
  have view : (setup w sel words).view cd = w.view cd :=
    (fill_frame (write w 0 (sel.getD 0)) 32 words cd).2.1
  unfold meter
  rw [view]

private def delivered (w : World) (u : Session) (sel : Option Nat) (words : List Nat) (r : CallReply) :=
  Machine.callWorld (setup w sel words) (tick u) (start sel) (count sel words.length) 0 32 r

private theorem send (cd : CallData) (k : Kind) (sel : Option Nat)
    (addr amt : Nat) (words : List Nat) (active : w.session = some u)
    (hs : s.length = h) (query : P .query) (call : P (.external (k.value (wrap256 amt)))) :
    let r := reply cd w u k sel addr amt words
    Run (invoke h k) cd P (addr :: amt :: start sel :: count sel words.length :: 0 :: 32 :: s)
      (setup w sel words) ((if r.success then 1 else 0) :: s) (delivered w u sel words r) := by
  have live : (setup w sel words).session = some u :=
    (fill_frame (write w 0 (sel.getD 0)) 32 words cd).1.trans active
  subst h
  dsimp only
  cases k
  · refine cat (takeGas rfl live query) ?_
    refine relax (RunsWith.host .call rfl rfl (fun _ e => Option.some.inj e ▸ call) ?_)
    intro pc
    dsimp only [Machine.interact,Option.map,Machine.callStep]
    rw [afterGas sel words cd active,prepared,meterSetup]; rfl
  · refine cat (localRun (Runs.swap (x := addr) (y := amt) (s := start sel :: count sel words.length :: 0 :: 32 :: s) rfl)) ?_
    refine cat (localRun (Runs.pop (x := amt) (s := addr :: start sel :: count sel words.length :: 0 :: 32 :: s) rfl)) ?_
    refine cat (takeGas rfl live query) ?_
    refine relax (RunsWith.host .staticcall rfl rfl (fun _ e => Option.some.inj e ▸ call) ?_)
    intro pc
    dsimp only [Machine.interact,Option.map,Machine.callStep]
    rw [afterGas sel words cd active,prepared,meterSetup]; rfl
  · refine cat (localRun (Runs.swap (x := addr) (y := amt) (s := start sel :: count sel words.length :: 0 :: 32 :: s) rfl)) ?_
    refine cat (localRun (Runs.pop (x := amt) (s := addr :: start sel :: count sel words.length :: 0 :: 32 :: s) rfl)) ?_
    refine cat (takeGas rfl live query) ?_
    refine relax (RunsWith.host .delegatecall rfl rfl (fun _ e => Option.some.inj e ▸ call) ?_)
    intro pc
    dsimp only [Machine.interact,Option.map,Machine.callStep]
    rw [afterGas sel words cd active,prepared,meterSetup]; rfl

private theorem readTake (n : Nat) (bs : Bytes) : readBE n (bs.take n) = readBE n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs => exact congrArg (b.toNat * 256^n + ·) (ih bs)

private theorem takeLength (n : Nat) (bs : Bytes) (large : n ≤ bs.length) : (bs.take n).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => cases large
    | cons b bs => exact congrArg Nat.succ (ih bs (Nat.le_of_succ_le_succ large))

private def masked (n v : Nat) : Nat :=
  wrap256 ((if wrap256 (if wrap256 n < wrap256 32 then 1 else 0) = 0 then 1 else 0) * v)

private theorem mask (m : Memory) (bs : Bytes) :
    masked (wrap256 bs.length) (memReadWord (memWriteBytes m 0 (bs.take 32)) 0) =
      if wrap256 bs.length < 32 then 0 else wrap256 (readBE 32 bs) := by
  unfold masked
  rw [wrap256_idempotent,show wrap256 32 = 32 from rfl]
  by_cases small : wrap256 bs.length < 32
  · rw [if_pos small,if_pos small,if_neg (by decide : wrap256 1 ≠ 0),Nat.zero_mul]; rfl
  · have enough : 32 ≤ bs.length :=
      Nat.le_of_not_lt fun short => small ((wrap256_of_lt (Nat.lt_trans short (by decide))).symm ▸ short)
    have copied := memReadBytes_write m 0 (bs.take 32)
    rw [takeLength 32 bs enough] at copied
    rw [if_neg small,if_neg small,if_pos (show wrap256 0 = 0 from rfl),Nat.one_mul,
      memReadWord,copied,readTake]

private theorem runMask (n v ok : Nat) (hs : s.length = h) :
    Run ((.push (h := h+3) ⟨0,by decide⟩ 32 : Closed (h+3) (h+4)).before <|
      .before (.dup ⟨2,by decide⟩ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))) <|
      .before (.plain .lt) <| .before .iszero <| .before .mul swap2)
      cd P (v :: n :: ok :: s) w (ok :: n :: masked n v :: s) w := by
  subst h
  refine cat (localRun (Runs.push _ _ (s := v :: n :: ok :: s) rfl)) ?_
  refine cat (localRun (Runs.dupAt (p := [32,v]) (x := n) (s := ok :: s) _ _ rfl rfl)) ?_
  refine cat (localRun (Runs.plain .lt (s := n :: 32 :: v :: n :: ok :: s)
    (t := (if wrap256 n < wrap256 32 then 1 else 0) :: v :: n :: ok :: s) rfl rfl rfl)) ?_
  refine cat (localRun (Runs.iszero (s := v :: n :: ok :: s) rfl)) ?_
  exact cat (localRun (Runs.mul (s := n :: ok :: s) rfl)) (runSwap2 rfl)

private theorem receive (u : Session) (sel : Option Nat) (words : List Nat) (r : CallReply)
    (hs : s.length = h) (query : P .query) :
    Run (response h) cd P ((if r.success then 1 else 0) :: s)
      (delivered w u sel words r) (result r s) (dst w u sel words r) := by
  subst h
  let ok := if r.success then 1 else 0
  let n := wrap256 r.data.length
  have actual : result r s = ok :: n :: masked n
      (memReadWord (delivered w u sel words r).memory 0) :: s :=
    congrArg (fun x => ok :: n :: x :: s) (mask (setup w sel words).memory r.data).symm
  rw [actual]
  have size : Run (.host (h := s.length+1) .returndatasize) cd P
      (ok :: s) (delivered w u sel words r) (n :: ok :: s) (delivered w u sel words r) :=
    relax (RunsWith.host (h := s.length+1) (s := ok :: s) (t := n :: ok :: s) (w := delivered w u sel words r) (w' := delivered w u sel words r) .returndatasize rfl rfl (fun _ e => Option.some.inj e ▸ query) (fun _ => rfl))
  refine cat size ?_
  refine cat (localRun (Runs.push0 (s := n :: ok :: s) rfl)) ?_
  exact cat (relax (RunsWith.mload (x := 0) (s := n :: ok :: s) rfl _)) (runMask n _ ok rfl)

theorem run (cd : CallData) (k : Kind) (sel : Option Nat) (addr amt : Nat) (words : List Nat)
    (active : w.session = some u) (space : 32+32*words.length < 65536)
    (fits : sel.getD 0 < 2^32) (hs : s.length = h) (query : P .query)
    (call : P (.external (k.value (wrap256 amt)))) :
    let r := reply cd w u k sel addr amt words
    RunsWith (code k sel words.length h) cd P (addr :: amt :: (words ++ s)) w
      (result r s) (dst w u sel words r) none := by
  dsimp only
  exact (cat (runPrepare sel addr amt words space fits hs) (cat (runParams sel _ hs space)
    (cat (send cd k sel addr amt words active hs query call) (receive u sel words _ hs query)))).toRuns

/-- A forbidden value transfer still evaluates the arguments and GAS.
The prefix ends precisely at CALL, before the host can commit any writes. -/
theorem forbidden {ops : List Opcode} {pc stop : Nat}
    (cd : CallData) (sel : Option Nat) (addr amt : Nat) (words : List Nat)
    (active : w.session = some u) (space : 32+32*words.length < 65536)
    (fits : sel.getD 0 < 2^32) (hs : s.length = h) (query : P .query)
    (nonzero : wrap256 amt ≠ 0) (p : Placed (code .call sel words.length h) ops pc stop ⟨⟩) :
    Lower.AtForbidden cd ops P ⟨pc,addr :: amt :: (words ++ s),w⟩ := by
  subst h
  obtain ⟨_,left,more⟩ := p.before
  obtain ⟨_,mid,rest⟩ := more.before
  obtain ⟨_,entry,_⟩ := rest.before
  obtain ⟨i,ask,hit⟩ := entry.before
  obtain ⟨atPc,_,limit⟩ := hit.op (.host .call)
  have live : (setup w sel words).session = some u :=
    (fill_frame (write w 0 (sel.getD 0)) 32 words cd).1.trans active
  obtain ⟨_,_,a⟩ := (runPrepare (P := P) (cd := cd) (w := w) sel addr amt words space fits
    (s := s) rfl).toRuns left
  obtain ⟨_,_,b⟩ := (runParams (P := P) (cd := cd) (w := setup w sel words)
    (x := addr) (y := amt) sel _ (s := s) rfl space).toRuns mid
  let input := addr :: amt :: start sel :: count sel words.length :: 0 :: 32 :: s
  obtain ⟨_,_,c⟩ := (takeGas (s := input) (cd := cd) rfl live query).toRuns ask
  refine Lower.AtForbidden.before (a.trans (b.trans c)) ?_
  let after := { setup w sel words with session := some (tick u) }
  let gas := meter u (setup w sel words) cd
  let m : Machine := ⟨i,gas :: input,after⟩
  let y := Machine.callStep cd m (tick u) .call gas addr amt (start sel)
    (count sel words.length) 0 32 s
  refine ⟨0,_,y,.refl _,?_,.inr (.inr (.inr ⟨wrap256 amt,?_,nonzero⟩))⟩
  · change m.step cd ops = some (.next y)
    have enough : m.stack.length ≤ 1024 := limit
    have here : nth? ops m.pc = some (.host .call) := atPc
    have resume : Machine.exec cd ops m (.host .call) = some (.next y) := rfl
    rw [Machine.step,if_pos enough,here,Option.bind_some,resume]
    exact if_pos (Nat.le_trans (Nat.le_add_right (s.length+1) 6) limit)
  · change m.access ops = _
    have here : nth? ops m.pc = some (.host .call) := atPc
    rw [Machine.access,here]; rfl

end Sonatina.Typed.Message
