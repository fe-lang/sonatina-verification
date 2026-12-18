import SonatinaExamples.Stele.Procedure
import Frontend.Stele.Dialect
import Backend.Evm

/-! # Scalar ABI compilation

The validation policy selects readable and writable slots separately.
Hashing uses two scratch words and log emission requires its own permission.
The call-table fragment uses the memory-preserving subset of this provider. -/

set_option autoImplicit false
namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower _root_.Frontend.Stele

def permits (s : State) : Access → Prop
  | .sload i => s.reads i = true
  | .sstore i => s.writes i = true
  | .external _ | .query => False
  | .tload _ | .tstore _ | .selfbalance => s.aux.enabled = true
  | .log => s.logs = true

def hashPair (cd : CallData) (key base : Nat) :=
  wrap256 (cd.hash (beBytes 32 key ++ beBytes 32 base))

def envData (cd : CallData) : Field → Nat
  | .this => cd.address
  | .origin => cd.origin
  | .gasprice => cd.gasprice
  | .coinbase => cd.coinbase
  | .timestamp => cd.timestamp
  | .number => cd.number
  | .prevrandao => cd.prevrandao
  | .gaslimit => cd.gaslimit
  | .chainid => cd.chainid
  | .basefee => cd.basefee
  | .selfbalance => cd.selfbalance

def refines (s : State) (cd : CallData) (w : World) :=
  s.fields = callFields cd ∧ s.store = w.storage ∧ s.hash = hashPair cd ∧
  s.aux.present = w.present cd ∧
  (s.aux.enabled = true → (∀ f, s.aux.read f = envData {cd with selfbalance := w.balance cd} f) ∧ s.aux.transient = w.transient ∧ s.aux.imm = cd.imm)

/-- The first two words are scratch. Shared calls that require exact
non-storage world equality use the stronger frame with `fixed = true`. -/
def change (fixed : Bool) (s t : State) (a b : World) :=
  s.reads = t.reads ∧ s.writes = t.writes ∧ s.logs = t.logs ∧
  (∀ j, 64 ≤ j → b.memory j = a.memory j) ∧ (∃ l, b.logs = a.logs ++ l) ∧
  s.aux.enabled = t.aux.enabled ∧ s.aux.token = t.aux.token ∧
  (fixed = true → b = {a with storage := b.storage})

private theorem nilLogs (xs : List Log) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

private theorem appendLogs (xs ys zs : List Log) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem changeStore {s t : State} {w dst : World} {fixed : Bool}
    (read : s.reads = t.reads) (write : s.writes = t.writes) (log : s.logs = t.logs)
    (same : dst = {w with storage := dst.storage}) (aux : s.aux.enabled = t.aux.enabled)
    (tok : s.aux.token = t.aux.token) :
    change fixed s t w dst :=
  ⟨read,write,log,fun j _ => (congrArg (fun a : World => a.memory j) same).trans rfl,
   ⟨[],(congrArg World.logs same).trans (nilLogs _).symm⟩,aux,tok,fun _ => same⟩

def provider (fixed : Bool) : Runtime L State Unit where
  machine := machine
  spec := spec
  ev := evidence
  Refines := refines
  Change := change fixed
  Reverts _ data := data = []
  Allowed := permits
  allowedMono := by
    intro s t a b ch q h
    cases q with
    | sload i => exact congrFun ch.1 i |>.trans h
    | sstore i => exact congrFun ch.2.1 i |>.trans h
    | query | external => exact h
    | tload | tstore | selfbalance => exact ch.2.2.2.2.2.1.trans h
    | log => exact ch.2.2.1.trans h
  refl := changeStore rfl rfl rfl rfl rfl rfl
  trans := by
    rintro _ _ _ _ _ dst ⟨a,b,c,d,⟨l,e⟩,u,o,f⟩ ⟨x,y,z,i,⟨r,j⟩,v,q,k⟩
    refine ⟨a.trans x,b.trans y,c.trans z,fun n h => (i n h).trans (d n h),⟨l ++ r,?_⟩,u.trans v,o.trans q,?_⟩
    · rw [j,e,appendLogs]
    · intro yes
      exact (k yes).trans (congrArg (fun w : World => {w with storage := dst.storage}) (f yes))

abbrev rt := provider false
abbrev closedRt := provider true

/-- ABI offsets and selectors fit shorter immediates. Keep arbitrary words
on the existing PUSH32 path. The width witness checks the emitted value. -/
private def immediate (n : Nat) : {w : Fin 32 // n % 256 ^ (w.val + 1) = wrap256 n} :=
  if h : n % 256^(0+1) = wrap256 n then ⟨⟨0,by decide⟩,h⟩
  else if h : n % 256^(1+1) = wrap256 n then ⟨⟨1,by decide⟩,h⟩
  else if h : n % 256^(3+1) = wrap256 n then ⟨⟨3,by decide⟩,h⟩
  else ⟨⟨31,by decide⟩,congrArg (fun m => n % m) (by decide : 256^32 = wordMod)⟩

set_option backward.match.sparseCases false in
def pureCode : PureCompiler (L := L) ops
  | _, _, .literal n, _ => some ⟨.push (immediate n).val n,3,by
      intro cd x s hs
      change Runs _ cd s (wrap256 n :: s) _
      obtain ⟨w,ok⟩ := immediate n
      dsimp only
      rw [← ok]
      exact Runs.push _ _ hs⟩
  | _, _, op, h => (compileWord () op h).map fun p => ⟨p.code,p.gas,p.sound⟩

namespace LocalCall

def target : Runtime Leaf Unit Unit where
  machine := Procedure.machine
  spec := Procedure.spec
  ev := Procedure.evidence
  Refines _ _ _ := True
  Change _ _ w w' := w' = w
  Reverts _ data := data = []
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := rfl
  trans h k := k.trans h

private def effects : EffectCompiler target
  | _, _, .revert, _ => some ⟨.emptyRevert (fun _ _ h => h)⟩

private def words : PureCompiler (L := Leaf) Procedure.ops :=
  fun op h => (pureCode op h).map fun c => ⟨c.code,c.gas,c.sound⟩

abbrev Body (p : Procedure) :=
  Calls.Routine (Calls.runtime target p.table p.provider) (.call ())

variable {R E : Type} {m : Runtime L R E} {watch : E → Prop}

abbrev invoke (p : Procedure) : L.Eff W W := .inr (.inr (.extra (.invoke p)))

/-- A scalar leaf only aborts or returns. It preserves both the caller's
world and the permission carried by the enclosing machine. -/
structure Policy (m : Runtime L R E) (watch : E → Prop) where
  stop : E
  agrees : ∀ p x s, m.machine (⟨invoke p,x⟩,s) = p.respond x stop s
  clean : ∀ data, m.Reverts stop data → data = []
  unmarked : ¬ watch stop

def lift (cfg : Policy m watch) (p : Procedure) (body : Body p) :
    Calls.Routine m (invoke p) watch := by
  refine ⟨body.body,?_,?_⟩
  · intro code pc endPc n atBody ret suffix hn x cd s w data out _ eq ref ok
    rw [cfg.agrees,Procedure.respond] at eq
    cases path : p.result x with
    | inl e =>
      cases e
      rw [path] at eq
      cases eq
      obtain ⟨dst,_,done⟩ := body.sound atBody ret suffix hn x (sent := ()) (w := w)
        (cd := cd) (data := data) (out := .inl ()) ⟨⟩ path True.intro (cfg.clean data ok)
      exact ⟨dst,True.intro,done.mono fun _ h => h.elim⟩
    | inr z =>
      rcases z with ⟨v,⟨⟩⟩
      rw [path] at eq
      cases eq
      obtain ⟨dst,⟨_,ch⟩,done⟩ := body.sound atBody ret suffix hn x (sent := ()) (w := w)
        (cd := cd) (data := data) (out := .inr (v,())) ⟨⟩ path True.intro True.intro
      change dst = w at ch
      subst dst
      exact ⟨w,⟨ref,m.refl⟩,done.mono fun _ h => h.elim⟩
  · intro code pc endPc n atBody ret suffix hn x cd s w e _ eq _ mark
    rw [cfg.agrees,Procedure.respond] at eq
    cases ep : p.result x <;> rw [ep] at eq <;> cases eq
    exact (cfg.unmarked mark).elim

set_option backward.match.sparseCases false in
private def lookup (p : Procedure) (r : Calls.Routine m (invoke p) watch)
    (es : List Lower.Entry) : Calls.Resolver m watch (r.entry :: es)
  | _, _, .inr (.inr (.extra (.invoke q))) =>
    (Procedure.same p q).map fun (h : PLift (p = q)) => by
      cases h.down
      exact ⟨r,.here⟩
  | _, _, _ => none

private def add (cfg : Policy m watch) (p : Procedure) (lib : Calls.Library m watch) :
    Calls.Library m watch :=
  match lib.resolve (invoke p) with
  | some _ => lib
  | none =>
    match Calls.compile target p.table p.provider words effects ⟨1,by decide⟩ () with
    | .error _ => lib
    | .ok body =>
      let r := lift cfg p body
      ⟨r.entry :: lib.entries,fun op =>
        (lookup p r lib.entries op).orElse fun _ =>
          (lib.resolve op).map fun t => ⟨t.routine,.there t.index⟩⟩

private abbrev Build (m : Runtime L R E) (watch : E → Prop) :=
  Calls.Library m watch → Bounce (Calls.Library m watch)

set_option backward.match.sparseCases false in
mutual
  private def collectK (cfg : Policy m watch) :
      {A : Sequent.Ty Unit} → {Γ Δ : Sequent.Ctx Unit} →
      Consumer L A Γ Δ → Build m watch → Build m watch
    | _,_,_, .covar, k, acc | _,_,_, .absurd, k, acc => .more fun _ => k acc
    | _,_,_, .loop b, k, acc => .more fun _ => collectK cfg b k acc
    | _,_,_, .caseSum l _ _ r, k, acc => .more fun _ =>
      collectK cfg l (fun acc => .more fun _ => collectK cfg r k acc) acc
    | _,_,_, .muTilde d, k, acc | _,_,_, .drop d, k, acc
    | _,_,_, .splitBoth d, k, acc | _,_,_, .splitFst d, k, acc | _,_,_, .splitSnd d, k, acc =>
      .more fun _ => collect cfg d k acc
  private def collect (cfg : Policy m watch) :
      {Γ Δ : Sequent.Ctx Unit} → Command L Γ Δ → Build m watch → Build m watch
    | _,_, .cut _ _ b, k, acc => .more fun _ => collectK cfg b k acc
    | _,_, .join d _ _ b, k, acc => .more fun _ =>
      collect cfg d (fun acc => .more fun _ => collectK cfg b k acc) acc
    | _,_, .perform (.inr (.inr (.extra (.invoke p)))) _ _ b, k, acc =>
      .more fun _ => collectK cfg b k (add cfg p acc)
    | _,_, .perform _ _ _ b, k, acc => .more fun _ => collectK cfg b k acc
end

/-- Discover the private entries of an arbitrary sequent. Unresolved
operations are rejected at their source path by the ordinary traversal. -/
def library (cfg : Policy m watch) {Γ Δ : Sequent.Ctx Unit} (d : Command L Γ Δ) :
    Calls.Library m watch :=
  (collect cfg d .done .empty).run

end LocalCall

def routines {Γ Δ : Sequent.Ctx Unit} (d : Command L Γ Δ) : Calls.Library rt (fun _ => False) :=
  LocalCall.library ⟨(),fun _ _ _ => rfl,fun _ h => h,fun h => h⟩ d


private def fields (fixed : Bool) : EffectCompiler
    ((provider fixed).restrict (P₁ := (CallEnv.sig ()).Pure) (E₁ := CallEnv ()) Sum.inl) :=
  compileCallEnv _ (by
    intro req s cd w ref
    change Sum.inr (CallEnv.read (V := Lower.V) s.fields req.op req.arg,s) = _
    rw [ref.1])
    (by intro _ _ _ _ bad; cases bad)

def basicEffects (fixed : Bool) : EffectCompiler (provider fixed)
  | _, _, .inl op, h => (fields fixed op h).map fun p =>
    ⟨Reply.inject (provider fixed) Sum.inl p.reply⟩
  | _, _, .inr (.inl .load), _ => some ⟨.returning .sload (some 2100) (by
    intro cd x s y t w pre eq ref
    cases eq
    refine ⟨w,ref,(provider fixed).refl,?_⟩
    intro l hl
    change RunsWith _ cd _ (x :: l) w (wrap256 (s.store (wrap256 x)) :: l) w _
    rw [ref.2.1]
    exact RunsWith.sload hl w pre.down) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inl .store), _ => some ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨k,x⟩ s y t w pre eq ref
    cases eq
    refine ⟨{w with storage := if w.present cd then Machine.store w.storage k x else w.storage},⟨ref.1,?_,ref.2.2⟩,
      changeStore rfl rfl rfl rfl rfl rfl,fun _ hl => RunsWith.sstore hl w pre.down⟩
    change (if s.aux.present then Machine.store s.store k x else s.store) =
      if w.present cd then Machine.store w.storage k x else w.storage
    rw [ref.2.1,ref.2.2.2.1]) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr .revert), _ => some ⟨.emptyRevert (fun _ _ h => h)⟩
  | _, _, .inr (.inr .hash), _ => none
  | _, _, .inr (.inr .log), _ => none
  | _, _, .inr (.inr (.extra _)), _ => none

private def small : Fin 32 := ⟨0,by decide⟩

private theorem splitBytes (m : Memory) (start m₁ m₂ : Nat) :
    memReadBytes m start (m₁ + m₂) =
      memReadBytes m start m₁ ++ memReadBytes m (start + m₁) m₂ := by
  induction m₁ generalizing start with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, show start + (n+1) = start + 1 + n by rw [Nat.add_assoc,Nat.add_comm n]]
    exact congrArg (List.cons (m start)) (ih (start+1))

private def put (w : World) (a x : Nat) : World :=
  { w.expand a 32 with memory := memWriteWord w.memory a x }

def hashCode (h : Nat) : Closed (h+2) (h+1) :=
  .before .push0 (.before .mstore
    (.before (.push small 32) (.before .mstore
      (.before (.push small 64) (.before .push0 .keccak256)))))

def hashed (w : World) (key base : Nat) := ((put (put w 0 key) 32 base).expand 0 64)

theorem hashRun {cd : CallData} {a : Access → Prop} {h : Nat} (w : World)
    (x b : Nat) (s : List Nat) (hs : s.length = h) :
    RunsWith (hashCode h) cd a (x :: b :: s) w (hashPair cd x b :: s) (hashed w x b) (some 73) := by
  let w₁ := put w 0 x
  let w₂ := put w₁ 32 b
  have key : memReadBytes w₂.memory 0 64 = beBytes 32 x ++ beBytes 32 b := by
    rw [splitBytes w₂.memory 0 32 32]
    change memReadBytes (memWriteWord w₁.memory 32 b) 0 32 ++
      memReadBytes (memWriteWord w₁.memory 32 b) 32 32 = _
    rw [memReadBytes_writeWord]
    delta memWriteWord
    rw [memReadBytes_disjoint w₁.memory 32 _ 0 32 (.inl (Nat.le_refl 32))]
    exact congrArg (fun l => l ++ beBytes 32 b) (memReadBytes_writeWord w.memory 0 x)
  unfold hashPair
  rw [← key]
  intro _ _ _ p
  have hs' : (b :: s).length = h + 1 := congrArg Nat.succ hs
  exact RunsWith.then (Runs.withWorld (Runs.push0 (s := x::b::s) (congrArg Nat.succ hs')) w)
    (RunsWith.then (RunsWith.mstore hs' w)
      (RunsWith.then (Runs.withWorld (Runs.push small 32 hs') w₁)
        (RunsWith.then (RunsWith.mstore hs w₁)
          (RunsWith.then (Runs.withWorld (Runs.push small 64 hs) w₂)
            (RunsWith.then (Runs.withWorld (Runs.push0 (s := 64::s) (congrArg Nat.succ hs)) w₂)
              (RunsWith.keccak256 hs w₂)))))) p

private theorem outside (m : Memory) (x : Nat) {a j : Nat} (ha : a ≤ 32) (hj : 64 ≤ j) :
    memWriteWord m a x j = m j :=
  memWriteBytes_outside _ _ _ (.inr (by
    rw [length_beBytes]
    exact Nat.le_trans (Nat.add_le_add_right ha 32) hj))

theorem hashScratch (w : World) (x b : Nat) (j : Nat) (hj : 64 ≤ j) :
    (hashed w x b).memory j = w.memory j :=
  (outside (memWriteWord w.memory 0 x) b (Nat.le_refl 32) hj).trans
    (outside w.memory x (Nat.zero_le 32) hj)

def eventCode (h : Nat) : Closed h h :=
  .before .push0 (.before .push0 (.log ⟨0,by decide⟩))

def eventWorld (w : World) := {w.expand 0 0 with logs := w.logs ++ [Log.mk [] []]}

theorem eventRun {cd : CallData} {a : Access → Prop} {h : Nat} (w : World)
    {s : List Nat} (hs : s.length = h) (ok : a .log) :
    RunsWith (eventCode h) cd a s w s (eventWorld w) (some 379) := by
  intro _ _ _ p
  exact RunsWith.then (Runs.withWorld (Runs.push0 hs) w)
    (RunsWith.then (Runs.withWorld (Runs.push0 (s := 0::s) (congrArg Nat.succ hs)) w)
      (RunsWith.log ⟨0,by decide⟩ (topics := []) (x := 0) (y := 0) rfl hs w ok)) p

def readCode (h : Nat) : Field → Closed h (h+1)
  | .this => .plain .address
  | .origin => .plain .origin
  | .gasprice => .plain .gasprice
  | .coinbase => .plain .coinbase
  | .timestamp => .plain .timestamp
  | .number => .plain .number
  | .prevrandao => .plain .prevrandao
  | .gaslimit => .plain .gaslimit
  | .chainid => .plain .chainid
  | .basefee => .plain .basefee
  | .selfbalance => .selfbalance

set_option backward.match.sparseCases false in
def readGas : Field → Nat
  | .selfbalance => 5
  | _ => 2

def mathCode (h : Nat) : Arithmetic → Closed (h+2) (h+1)
  | .bitAnd => .plain .and
  | .bitOr => .plain .or
  | .bitXor => .plain .xor
  | .shl => .plain .shl
  | .shr => .plain .shr
  | .sar => .plain .sar
  | .sdiv => .plain .sdiv
  | .srem => .plain .smod
  | .exp => .exp

set_option backward.match.sparseCases false in
def mathGas : Arithmetic → Option Nat
  | .sdiv | .srem => some 5
  | .exp => none
  | _ => some 3

theorem mathRun (h : Nat) (op : Arithmetic) (x y : Nat) (cd : CallData) (w : World)
    (p : Access → Prop) (l : List Nat) (hl : l.length = h) :
    RunsWith (mathCode h op) cd p (x :: y :: l) w
      ((op.apply (Scalar.ofNat x) (Scalar.ofNat y)).val :: l) w (mathGas op) := by
  cases op
  case exp =>
    intro _ _ _ placed
    exact ⟨_,True.intro, (Runs.exp (x := x) (y := y) hl w placed).mono (fun _ h => h.elim)⟩
  all_goals
    unfold mathCode
    subst h
    apply Runs.withWorld
    refine Runs.plain _ ?_ ?_ ?_ <;> rfl

theorem envRun (h : Nat) (f : Field) (cd : CallData) (w : World)
    (p : Access → Prop) (ok : p .selfbalance) (l : List Nat) (hl : l.length = h) :
    RunsWith (readCode h f) cd p l w (wrap256 (envData {cd with selfbalance := w.balance cd} f) :: l) w (some (readGas f)) := by
  cases f
  case selfbalance => exact RunsWith.selfbalance hl w ok
  all_goals
    unfold readCode
    subst h
    apply Runs.withWorld
    refine Runs.plain _ ?_ ?_ ?_ <;> rfl

set_option backward.match.sparseCases false in
def effects : EffectCompiler rt
  | _, _, .inr (.inr (.extra (.env f))), h => some ⟨.returning (readCode h f) (some (readGas f)) (by
      intro cd x s y t w pre eq ref
      cases eq
      refine ⟨w,ref,rt.refl,?_⟩
      intro l hl
      change RunsWith _ cd _ l w (wrap256 (s.aux.read f) :: l) w _
      rw [(ref.2.2.2.2 pre.down).1 f]
      exact envRun h f cd w _ pre.down l hl) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr (.extra .bitNot)), h => some ⟨.returning (.plain .not) (some 3) (by
      intro cd x s y t w pre eq ref
      change Sum.inr (α := Unit) ((Scalar.lnot (Scalar.ofNat x)).val,s) = Sum.inr (y,t) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
      refine ⟨w,ref,rt.refl,?_⟩
      intro l hl
      subst h
      apply Runs.withWorld
      refine Runs.plain .not ?_ ?_ ?_ <;> rfl)
        (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr (.extra (.binary op))), h => some ⟨.returning (mathCode h op) (mathGas op) (by
      rintro cd ⟨x,y⟩ s z t w pre eq ref
      cases eq
      exact ⟨w,ref,rt.refl,mathRun h op x y cd w _⟩) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr (.extra (.immutable name))), h =>
    some ⟨.returning (.pushSymbol name) (some 3) (by
      intro cd x s y t w pre eq ref
      cases eq
      refine ⟨w,ref,rt.refl,?_⟩
      intro l hl
      change RunsWith _ cd _ l w (wrap256 (s.aux.imm name) :: l) w _
      rw [(ref.2.2.2.2 pre.down).2.2]
      exact Runs.withWorld (Runs.pushSymbol name hl) w)
      (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr (.extra (.invoke _))), _ => none
  | _, _, .inr (.inr (.extra (.message _))), _
  | _, _, .inr (.inr (.extra (.query _))), _
  | _, _, .inr (.inr (.extra .gas)), _ => none
  | _, _, .inr (.inr (.extra .tload)), _ => some ⟨.returning .tload (some 100) (by
      intro cd x s y t w pre eq ref
      cases eq
      refine ⟨w,ref,rt.refl,?_⟩
      intro l hl
      change RunsWith _ cd _ (x :: l) w (wrap256 (s.aux.transient (wrap256 x)) :: l) w _
      rw [(ref.2.2.2.2 pre.down).2.1]
      exact RunsWith.tload hl w pre.down) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr (.extra .tstore)), _ => some ⟨.returning .tstore (some 100) (by
      rintro cd ⟨k,x⟩ s y t w pre eq ref
      cases eq
      refine ⟨{w with transient := if w.present cd then Machine.store w.transient k x else w.transient},
        ⟨ref.1,ref.2.1,ref.2.2.1,ref.2.2.2.1,fun _ => ?_⟩,⟨rfl,rfl,rfl,fun _ _ => rfl,
          ⟨[],(nilLogs _).symm⟩,rfl,rfl,fun h => nomatch h⟩,
        fun _ hl => RunsWith.tstore hl w pre.down⟩
      have aux := ref.2.2.2.2 pre.down
      refine ⟨aux.1,?_,aux.2.2⟩
      change (if s.aux.present then Machine.store s.aux.transient k x else s.aux.transient) =
        if w.present cd then Machine.store w.transient k x else w.transient
      rw [ref.2.2.2.1,aux.2.1]) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr .hash), _ => some ⟨.returning (hashCode _) (some 73) (by
      rintro cd ⟨key,base⟩ s y t w _ eq ref
      cases eq
      refine ⟨hashed w key base,ref,⟨rfl,rfl,rfl,hashScratch w key base,
        ⟨[],(nilLogs _).symm⟩,rfl,rfl,fun h => nomatch h⟩,?_⟩
      intro l hl
      change RunsWith _ cd _ (key :: base :: l) w (s.hash key base :: l) _ _
      rw [ref.2.2.1]
      exact hashRun w key base l hl) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr .log), _ => some ⟨.returning (eventCode _) (some 379) (by
      intro cd x s y t w pre eq ref
      cases eq
      exact ⟨eventWorld w,ref,⟨rfl,rfl,rfl,fun _ _ => rfl,
        ⟨[⟨[],[]⟩],rfl⟩,rfl,rfl,fun h => nomatch h⟩,fun _ hs => eventRun w hs pre.down⟩)
      (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, op, h => basicEffects false op h

abbrev Term := Command L [] [W]

/-- Choose the ABI result layout independently of scalar elaboration. -/
def compilerFor {Δ : Sonatina.Sequent.Ctx Unit} (ret : Prelude.All ReturnCode Δ) :
    Backend.Compiler.{0,0,0,0,0,0,0,0,0,0} (L := L) (Δ := Δ) (Γ := []) evmMachine rt ops
      Input.empty.read (encodeReturns ret) (Typed.Driver.Metrics (Option Nat)) :=
  Typed.Driver.compiler (L := L) (Δ := Δ) rt ops .empty (encodeReturns ret)
    (fun d => compileToExcept pureCode effects ⟨1,by decide⟩ .empty d ret (routines d))

def compiler := compilerFor (Δ := [W]) (.word,⟨⟩)

abbrev Artifact (d : Term) := {a : Sonatina.Driver.Artifact compiler.target // a.source = d}

def compile (d : Term) : Checked (Artifact d) := compiler.target.prepare d

def entry (cd : CallData) (w : World) : State :=
  { fields := callFields cd, store := w.storage, hash := hashPair cd, aux.present := w.present cd }

def outcome (w : World) : Option Nat → Outcome
  | some n => .returned (beBytes 32 n) w.storage w.logs w.transient w.snapshot
  | none => .reverted []

theorem execute {d : Term} (a : Artifact d) (cd : CallData) (w : World) (expected : Option Nat)
    (v : Command.Verify ops spec true (_root_.Frontend.Stele.Result (entry cd w) expected)
      d ⟨⟩ (entry cd w)) :
    ∃ g, Within a.val.metrics.gas g ∧
      Machine.EndsIn cd a.val.code (fun _ => False) ⟨0,[],w⟩ g (outcome w expected) := by
  rcases a with ⟨a,rfl⟩
  obtain ⟨⟨p,code,bound⟩⟩ := compiler.certify a
  change p.bound = a.metrics.gas at bound
  rw [← code,← bound]
  have run := p.ofTotal cd (w := w) ⟨rfl,rfl,rfl,rfl,fun h => Bool.noConfusion h⟩ v (fun _ _ => ⟨[],rfl⟩)
  have empty : ∀ z, permits (entry cd w) z → False := by intro z h; cases z <;> cases h
  rcases run with ⟨e | ⟨z,t⟩,_,receipt,done⟩
  · obtain ⟨data,clean,g,le,ends⟩ := done
    cases clean
    rw [receipt.down]
    exact ⟨g,le,ends.mono empty⟩
  · obtain ⟨g,dst,le,ends,ref,ch⟩ := done
    obtain ⟨value,rfl⟩ := receipt.down
    change Machine.EndsIn _ _ _ _ _ (.returned _ dst.storage dst.logs dst.transient dst.snapshot) at ends
    rw [← ref.2.1,ends.frame.2 (empty .log),ends.noTransient (fun _ h => h) (fun i => empty (.tstore i)),ends.noSnapshot (fun i => empty (.external i))] at ends
    rw [value]
    cases z with
    | inl => exact ⟨g,le,ends.mono empty⟩
    | inr z => exact z.elim

end SonatinaExamples.Stele
