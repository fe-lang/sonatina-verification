import Backend.Evm.Steps.Message
import SteleBridge.Mode
import SteleBridge.SourceHost
import SonatinaExamples.Stele.Link

/-!
# Static scalar execution

One monitored program runs with a fixed frame permission. In a static frame the
provider stops at the first store, event or nonzero value send. Monitoring
exhibits the permitted prefix and the pending machine step, even for a
write of the current value followed by an infinite loop. Mutable execution
uses the same assembled fragment.
-/

set_option autoImplicit false
namespace SteleBridge.Static
open Prelude Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower
open Frontend.Stele SonatinaExamples.Stele

def allowed (write : Bool) : Access → Prop
  | .external v => v = 0 ∨ write = true
  | .query => True
  | .sload _ | .tload _ | .selfbalance => True
  | .sstore _ | .log | .tstore _ => write = true

def input (cd : CallData) (st tr : Storage) (r : Bool) : State :=
  { fields := callFields cd, store := st, reads := fun _ => r, writes := fun _ => r
    hash := hashPair cd, logs := true
    aux := { enabled := true, read := envData cd, transient := tr, imm := cd.imm, present := cd.present } }

/-- The effect interpreter and target read one cursor and one account snapshot.
All local storage operations preserve both. A message replaces both together. -/
def active (s : State) (w : World) : Prop :=
  ∃ u, w.session = some u ∧ s.aux.host = sourceHost u.host ∧
    s.aux.index = u.index ∧ s.aux.token = u.token

def runtime : Runtime L Frame Bool where
  machine := monitor
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev _ _ := ⟨⟩
  Refines s cd w := refines s.2 cd w ∧ s.2.aux.enabled = true ∧ active s.2 w
  Change s t _ _ := s.1 = t.1
  Reverts flag data := flag = false ∧ data = []
  Allowed s := allowed s.1
  allowedMono := by
    intro s t a b same q h
    rw [same]
    exact h
  refl := rfl
  trans := Eq.trans

private theorem view {s : State} {cd : CallData} {w : World} (ref : refines s cd w)
    (on : s.aux.enabled = true) (live : active s w) :
    hostView s.account = w.view cd := by
  obtain ⟨u,eq,_,_,token⟩ := live
  obtain ⟨read,tr,_⟩ := ref.2.2.2.2 on
  unfold hostView State.account World.view
  dsimp
  rw [eq,token,ref.2.1,ref.2.2.2.1,read .selfbalance,tr]
  rfl

private def queryCode (h : Nat) : Query → Closed (h+1) (h+1)
  | .balance => .host .balance
  | .extcodesize => .host .extcodesize
  | .extcodehash => .host .extcodehash
  | .blockhash => .host .blockhash

private theorem queryRun (h : Nat) (q : Query) :
    Returns runtime (.inr (.inr (.extra (.query q)))) h
      (queryCode h q) (some ((hostQuery q).gasBound 0 [])) := by
  intro cd x s y t w pre eq ref
  cases eq
  refine ⟨w,ref,rfl,?_⟩
  intro l hl
  change RunsWith _ cd _ (x :: l) w (s.2.query q x :: l) w _
  obtain ⟨u,session,host,index,_⟩ := ref.2.2
  have v := view ref.1 ref.2.1 ref.2.2
  unfold State.query
  rw [host,index]
  change RunsWith _ _ _ _ _ (wrap256 (u.host.query u.index (hostQuery q) x
    (hostView s.2.account)) :: l) _ _
  rw [v]
  subst h
  have ew : {w with session := some u} = w := by rw [← session]
  cases q <;> apply RunsWith.host <;> try rfl
  all_goals first
    | intro k e; cases e; trivial
    | intro pc; simp only [Machine.interact,session,Option.map_some]; unfold Machine.queryStep; rw [ew]; rfl

private theorem gasRun (h : Nat) :
    Returns runtime (.inr (.inr (.extra .gas))) h (.host .gas) (some 2) := by
  intro cd x s y t w pre eq ref
  cases eq
  obtain ⟨u,session,host,index,token⟩ := ref.2.2
  refine ⟨{w with session := some {u with index := u.index+1}},
    ⟨ref.1,ref.2.1,_,rfl,host,congrArg Nat.succ index,token⟩,rfl,?_⟩
  intro l hl
  change RunsWith _ cd _ l w (wrap256 (s.2.aux.host.gas s.2.aux.index s.2.account) :: l) _ _
  rw [host,index]
  change RunsWith _ cd _ l w (wrap256 (u.host.query u.index .gas 0 (hostView s.2.account)) :: l) _ _
  rw [view ref.1 ref.2.1 ref.2.2]
  subst h
  refine RunsWith.host .gas rfl rfl (fun _ e => ?_) ?_
  · cases e; trivial
  · intro pc; rw [Machine.interact,session]; rfl

private def fields : EffectCompiler
    (runtime.restrict (P₁ := (CallEnv.sig ()).Pure) (E₁ := CallEnv ()) Sum.inl) :=
  compileCallEnv _ (by
    intro req s cd w ref
    change Sum.inr (CallEnv.read (V := Lower.V) s.2.fields req.op req.arg,s) = _
    rw [ref.1.1])
    (by intro _ _ _ _ bad; cases bad)

/-- Recognized at the exact step the external interpreter would check
permissions, before modifying the frame. -/
private theorem first {h : Nat} :
    Detects runtime (· = true) (.inr (.inl .store)) h (.sstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .sstore
  refine ⟨0,_,⟨pc+1,l,{w with storage := if w.present cd then Machine.store w.storage k x else w.storage}⟩,.refl _,?_,.inl ⟨wrap256 k,?_⟩⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem firstTransient {h : Nat} :
    Detects runtime (· = true) (.inr (.inr (.extra .tstore))) h (.tstore (h := h)) := by
  rintro cd ⟨k,x⟩ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨atPc,_,limit⟩ := p.op .tstore
  let tr := if w.present cd then Machine.store w.transient k x else w.transient
  refine ⟨0,_,⟨pc+1,l,{w with transient := tr}⟩,.refl _,?_,.inr (.inr (.inl ⟨wrap256 k,?_⟩))⟩
  · change Machine.step cd code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨pc,k :: x :: l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem firstLog {h : Nat} :
    Detects runtime (· = true) (.inr (.inr .log)) h (eventCode h) := by
  rintro cd _ s e w pre eq mark ref l rfl code pc stop p
  obtain ⟨_,push₁,rest⟩ := p.before
  obtain ⟨k,push₂,emit⟩ := rest.before
  obtain ⟨atPc,_,limit⟩ := emit.op (.log _)
  have go := (Runs.push0 (s := l) (cd := cd) rfl w push₁).trans
    (Runs.push0 (s := 0::l) rfl w push₂)
  refine AtForbidden.before (go.mono (fun _ h => h.elim)) ?_
  refine ⟨0,_,⟨k+1,l,eventWorld w⟩,.refl _,?_,.inr (.inl ?_)⟩
  · change Machine.step cd code ⟨k,0::0::l,w⟩ = _
    change l.length + 2 ≤ 1024 at limit
    simp only [Machine.step,List.length_cons,if_pos limit,atPc]
    exact if_pos (Nat.le_trans (Nat.le_add_right _ 2) limit)
  · change Machine.access code ⟨k,0::0::l,w⟩ = _
    simp only [Machine.access, atPc]; rfl

private theorem returning {L : Sig.{0,0,0}} {runtime : Runtime L Frame Bool}
    {A B : Sequent.Ty L.Base} {h : Nat} {op : L.Eff A B}
    (reply : Lower.Reply runtime h op)
    (no : ∀ s x e, runtime.machine (⟨op,x⟩,s) = .inl e → False) :
    reply.detects (· = true) := by
  cases reply <;> intro cd x s e w pre eq <;> exact (no _ _ _ eq).elim

namespace MessageCode

private def kind : CallKind → Message.Kind
  | .call => .call
  | .staticcall => .staticcall
  | .delegatecall => .delegatecall

variable {n h : Nat} {c : CallInfo n}

private theorem arity (n : Nat) (x : Val Lower.V (Args n)) : (Args.words n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih x.2)

private theorem encode (n : Nat) (x : Val Lower.V (Args n)) : enc (Args n) x = Args.words n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons x.1) (ih x.2)

private theorem height (h n : Nat) : h+n+2 = h + width (.tensor Pair (Args n)) := by
  have e : width (Args n) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 1 + width (Args n) = n+1
      rw [ih,Nat.add_comm]
  change h+n+2 = h+(2+width (Args n))
  rw [e,Nat.add_comm 2,Nat.add_assoc]

private def body (c : CallInfo n) (h : Nat) :
    Closed (h + width (.tensor Pair (Args n))) (h+3) :=
  cast (congrArg (fun i => Closed i (h+3)) (height h n))
    (Message.code (kind c.kind) c.selector n h)

private theorem placed {ops pc stop}
    (p : Placed (body c h) ops pc stop ⟨⟩) (args : Val Lower.V (Args n)) :
    Placed (Message.code (kind c.kind) c.selector (Args.words n args).length h) ops pc stop ⟨⟩ := by
  rw [arity]
  exact transfer (height h n) _ p
where
  transfer {i j : Nat} (eq : i = j) (f : Closed i (h+3)) :
      Placed (cast (congrArg (fun v => Closed v (h+3)) eq) f) ops pc stop ⟨⟩ →
        Placed f ops pc stop ⟨⟩ := by cases eq; exact id

private structure Link (s : State) (u : Session) : Prop where
  host : s.aux.host = sourceHost u.host
  index : s.aux.index = u.index

private theorem afterCall {s : Frame} {cd : CallData} {w : World} {u : Session}
    (ref : runtime.Refines s cd w) (link : Link s.2 u) (sel : Option Nat) (words : List Nat) (r : CallReply) :
    runtime.Refines (s.1,s.2.next (response r)) cd (Message.dst w u sel words r) := by
  refine ⟨⟨ref.1.1,rfl,ref.1.2.2.1,rfl,fun _ => ⟨?_,rfl,(ref.1.2.2.2.2 ref.2.1).2.2⟩⟩,
    ref.2.1,_,rfl,link.host,congrArg (· + 2) link.index,rfl⟩
  intro f
  have e := (ref.1.2.2.2.2 ref.2.1).1
  cases f <;> first | rfl | exact e _

private theorem answered {s : Frame} {cd : CallData} {w : World} {u : Session}
    (ref : runtime.Refines s cd w) (link : Link s.2 u)
    (c : CallInfo n) (x : Val Lower.V (.tensor Pair (Args n))) :
    let r := Message.reply cd w u (kind c.kind) c.selector x.1.1 x.1.2 (Args.words n x.2)
    s.2.message c x =
      (((if r.success then 1 else 0),wrap256 r.data.length,
        if wrap256 r.data.length < 32 then 0 else wrap256 (readBE 32 r.data)),s.2.next (response r)) := by
  unfold State.message
  rw [link.host,link.index]
  unfold sourceHost
  dsimp only
  rw [view ref.1 ref.2.1 ref.2.2]
  cases c with
  | mk k sel => cases k <;> rfl

private theorem permission (k : CallKind) (b : Bool) (amt : Nat)
    (e : (b || k != .call || wrap256 amt == 0) = true) :
    allowed b (.external ((kind k).value (wrap256 amt))) := by
  cases k with
  | call =>
    change wrap256 amt = 0 ∨ b = true
    cases b with
    | false =>
      cases v : wrap256 amt with
      | zero => exact .inl rfl
      | succ => rw [v] at e; contradiction
    | true => exact .inr rfl
  | _ => exact .inl rfl

private theorem sound (space : 32+32*n < 65536) (fits : c.selector.getD 0 < 2^32) :
    Returns runtime (.inr (.inr (.extra (.message c)))) h (body c h) none := by
  intro cd x s y t w pre eq ref
  change tag s.1 id (if s.1 || c.kind != .call || wrap256 x.1.2 == 0 then
    .inr (s.2.message c x) else .inl true) = .inr (y,t) at eq
  split at eq
  · rename_i perm
    obtain ⟨u,session,host,index,_⟩ := ref.2.2
    rw [answered (u := u) ref ⟨host,index⟩ c x] at eq
    cases eq
    refine ⟨_,afterCall (u := u) ref ⟨host,index⟩ c.selector (Args.words n x.2) _,rfl,?_⟩
    intro l hl code pc stop p
    have auth := permission c.kind s.1 x.1.2 perm
    have run := Message.run cd (kind c.kind) c.selector x.1.1 x.1.2 (Args.words n x.2)
      session (by rw [arity]; exact space) fits hl (show allowed s.1 .query from trivial) auth (placed p x.2)
    change ∃ g, _ ∧ Machine.ReachesIn _ _ _ ⟨pc,x.1.1 :: x.1.2 :: (enc (Args n) x.2 ++ l),w⟩ _ _
    rw [encode]
    exact run
  · cases eq

private theorem detects (space : 32+32*n < 65536) (fits : c.selector.getD 0 < 2^32) :
    Detects runtime (· = true) (.inr (.inr (.extra (.message c)))) h (body c h) := by
  intro cd x s e w pre eq _ ref l hl code pc stop p
  change tag s.1 id (if s.1 || c.kind != .call || wrap256 x.1.2 == 0 then
    .inr (s.2.message c x) else .inl true) = .inl e at eq
  split at eq
  · cases eq
  · rename_i disabled
    have bad : c.kind = .call := by
      cases k : c.kind with
      | call => rfl
      | staticcall | delegatecall =>
        exact (disabled (by rw [k]; cases s.1 <;> rfl)).elim
    have nz : wrap256 x.1.2 ≠ 0 := by
      intro z
      apply disabled
      rw [z]
      cases s.1 <;> cases c.kind <;> rfl
    obtain ⟨u,session,_⟩ := ref.2.2
    have q := placed p x.2
    rw [bad] at q
    change AtForbidden _ _ _ ⟨pc,x.1.1 :: x.1.2 :: (enc (Args n) x.2 ++ l),w⟩
    rw [encode]
    exact Message.forbidden cd c.selector x.1.1 x.1.2 (Args.words n x.2)
      session (by rw [arity]; exact space) fits hl trivial nz q

end MessageCode

private def observers : Observers runtime (· = true) := by
  intro A B op h
  cases op with
  | inl op =>
    refine (fields op h).map fun p => ⟨Reply.inject runtime Sum.inl p.reply,?_⟩
    exact returning _ (fun _ _ _ eq => by cases eq)
  | inr op => cases op with
    | inl op => cases op with
      | load =>
        refine some ⟨.returning .sload (some 2100) ?_ ?_,?_⟩
        · intro cd x s y t w pre eq ref
          cases eq
          refine ⟨w,ref,runtime.refl,?_⟩
          intro l hl
          change RunsWith _ cd _ (x :: l) w (wrap256 (s.2.store (wrap256 x)) :: l) w _
          rw [ref.1.2.1]
          exact RunsWith.sload hl w trivial
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | store =>
        refine some ⟨.returning .sstore (some 22100) ?_ ?_,?_⟩
        · rintro cd ⟨k,x⟩ ⟨_|_,s⟩ y t w pre eq ref <;> cases eq
          refine ⟨{w with storage := if w.present cd then Machine.store w.storage k x else w.storage},
            ⟨⟨ref.1.1,?_,ref.1.2.2⟩,ref.2⟩,rfl,fun _ hl => RunsWith.sstore hl w (rfl : true = true)⟩
          change (if s.aux.present then Machine.store s.store k x else s.store) =
            if w.present cd then Machine.store w.storage k x else w.storage
          have hs : s.store = w.storage := ref.1.2.1
          have hp : s.aux.present = w.present cd := ref.1.2.2.2.1
          rw [hs,hp]
        · rintro x ⟨_|_,s⟩ e data eq clean <;> cases eq
          cases clean.1
        · exact first (h := h)
    | inr op => cases op with
      | revert =>
        refine some ⟨.emptyRevert (fun _ _ h => h.2),?_⟩
        intro cd x s e w pre eq mark
        cases eq
        cases mark
      | hash =>
        refine some ⟨.returning (hashCode h) (some 73) ?_ ?_,?_⟩
        · rintro cd ⟨key,base⟩ s y t w _ eq ref
          cases eq
          refine ⟨hashed w key base,ref,rfl,?_⟩
          intro l hl
          change RunsWith _ cd _ (key :: base :: l) w (s.2.hash key base :: l) _ _
          rw [ref.1.2.2.1]
          exact hashRun w key base l hl
        · intro x s e data eq; cases eq
        · intro cd x s e w pre eq; cases eq
      | extra f => cases f with
        | gas =>
          refine some ⟨.returning (.host .gas) (some 2) (gasRun h) ?_,?_⟩
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | query q =>
          refine some ⟨.returning (queryCode h q) _ (queryRun h q) ?_,?_⟩
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | @message n c =>
          by_cases space : 32+32*n < 65536
          · by_cases fits : c.selector.getD 0 < 2^32
            · refine some ⟨.returning (MessageCode.body c h) none (MessageCode.sound space fits) ?_,
                ?_⟩
              intro x s e data eq clean
              change tag s.1 id (if s.1 || c.kind != .call || wrap256 x.1.2 == 0 then
                .inr (s.2.message c x) else .inl true) = .inl e at eq
              split at eq <;> cases eq
              cases clean.1
              exact MessageCode.detects (h := h) (c := c) space fits
            · exact none
          · exact none
        | tstore =>
          refine some ⟨.returning .tstore (some 100) ?_ ?_,?_⟩
          · rintro cd ⟨k,x⟩ ⟨_|_,s⟩ y t w pre eq ref <;> cases eq
            refine ⟨{w with transient := if w.present cd then Machine.store w.transient k x else w.transient},
              ⟨⟨ref.1.1,ref.1.2.1,ref.1.2.2.1,ref.1.2.2.2.1,fun _ => ?_⟩,ref.2⟩,
              rfl,fun _ hl => RunsWith.tstore hl w (rfl : true = true)⟩
            have aux := ref.1.2.2.2.2 ref.2.1
            refine ⟨aux.1,?_,aux.2.2⟩
            change (if s.aux.present then Machine.store s.aux.transient k x else s.aux.transient) =
              if w.present cd then Machine.store w.transient k x else w.transient
            have ht : s.aux.transient = w.transient := aux.2.1
            have hp : s.aux.present = w.present cd := ref.1.2.2.2.1
            rw [ht,hp]
          · rintro x ⟨_|_,s⟩ e data eq clean <;> cases eq
            cases clean.1
          · exact firstTransient
        | invoke p =>
          refine (LocalCall.compile p h).map fun body =>
            ⟨LocalCall.reply runtime false body ?_ (fun _ h => h.2),?_⟩
          · intro x s
            change tag s.1 id (p.respond x false s.2) = p.respond x false s
            unfold Procedure.respond
            cases p.result x <;> rfl
          · intro cd x s e w pre eq mark
            change tag s.1 id (p.respond x false s.2) = .inl e at eq
            unfold Procedure.respond at eq
            cases ep : p.result x <;> rw [ep] at eq <;> cases eq
            cases mark
        | tload =>
          refine some ⟨.returning .tload (some 100) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            change RunsWith _ cd _ (x :: l) w (wrap256 (s.2.aux.transient (wrap256 x)) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2.1).2.1]
            exact RunsWith.tload hl w trivial
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | env field =>
          refine some ⟨.returning (readCode h field) (some (readGas field)) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            change RunsWith _ cd _ l w (wrap256 (s.2.aux.read field) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2.1).1 field]
            exact envRun h field cd w _ trivial l hl
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | bitNot =>
          refine some ⟨.returning (.plain .not) (some 3) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            change Sum.inr (α := Bool) ((Scalar.lnot (Scalar.ofNat x)).val,s) = Sum.inr (y,t) at eq
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            subst h
            apply Runs.withWorld
            refine Runs.plain .not ?_ ?_ ?_ <;> rfl
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | binary op =>
          refine some ⟨.returning (mathCode h op) (mathGas op) ?_ ?_,?_⟩
          · rintro cd ⟨x,y⟩ s z t w pre eq ref
            cases eq
            exact ⟨w,ref,runtime.refl,mathRun h op x y cd w _⟩
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
        | immutable name =>
          refine some ⟨.returning (.pushSymbol name) (some 3) ?_ ?_,?_⟩
          · intro cd x s y t w pre eq ref
            cases eq
            refine ⟨w,ref,runtime.refl,?_⟩
            intro l hl
            change RunsWith _ cd _ l w (wrap256 (s.2.aux.imm name) :: l) w _
            rw [(ref.1.2.2.2.2 ref.2.1).2.2]
            exact Runs.withWorld (Runs.pushSymbol name hl) w
          · intro x s e data eq; cases eq
          · intro cd x s e w pre eq; cases eq
      | log =>
        refine some ⟨.returning (eventCode h) (some 379) ?_ ?_,?_⟩
        · rintro cd x ⟨_|_,s⟩ y t w _ eq ref <;> cases eq
          exact ⟨eventWorld w,ref,rfl,fun _ hs => eventRun w hs (rfl : true = true)⟩
        · rintro x ⟨_|_,s⟩ e data eq clean <;> cases eq
          cases clean.1
        · exact firstLog (h := h)

abbrev Term := ScopedCmd L [] [Pair]
abbrev Program (d : Term) :=
  MonitoredIn.{0,0,0,0,0,0} runtime ops .empty d.thin d.term encodePair (· = true)

/-- Each effect reply certifies ordinary execution and detection of the
first forbidden access, so assembly produces a single two-mode artifact. -/
def target : Typed.Driver.Target Term (Option Nat) where
  Lowered := Program
  lower d := compileWatchingIn pureCode observers widthPC .empty d.thin d.term mixedReturn
  fragment p := p.fragment
  gas p := p.gas

abbrev Out := Relational.Out State Bool (ExitVal Lower.V [Pair])

end SteleBridge.Static
