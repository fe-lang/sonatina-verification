import SteleBridge.ElabLeaf
import SteleBridge.BodySound
import SteleBridge.Ingested
import SteleBridge.Dispatch
import SonatinaExamples.Stele.ABI

/-!
# Finite simulation of the scalar ABI dispatcher

The decoder reads parameters in declaration order, validating each scalar
before binding it. Its continuation receives exactly the locals produced by
the source decoder. Dispatch needs no assumptions about loop termination.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open EvmBridge Sonatina Sonatina.Sequent Sonatina.Frontend
open Frontend.Stele Frontend.Stele.Internal Builder

variable {Γ : Internal.Ctx} {p : Bool} {σ : State} {k : Nat} {out : Result p}

private theorem fail_eq (p : Bool) (ρ : Env V Γ) (σ : State) (k : Nat) :
    cmd (machineFor p) (D := [Pair]) fail ρ σ k = some (.inl (revert p)) := by
  rw [fail, cmd_perform]
  cases p <;> rfl

private theorem load_eq {cd : CallData} (fields : σ.fields = Typed.Lower.callFields cd)
    (off : Nat) (bound : off < wordMod) (p : Bool) (ρ : Env V Γ)
    (d : C [Pair] (W :: Γ)) (k : Nat) :
    cmd (machineFor p) (call (.inl .calldataload) (lit off) d) ρ σ k =
      cmd (machineFor p) d (cd.word off,ρ) σ k := by
  have load : σ.fields.calldataload off = cd.word off := by
    rw [fields]; exact wrap256_of_lt (readBE_lt 32 _)
  rw [cmd_call,prod_lit,wrap256_of_lt bound]
  rw [← load]
  cases p <;> rfl

private theorem branch_lt (p : Bool) (ρ : Env V Γ) (a : P Γ)
    (n : Nat) (bound : n < wordMod) (yes no : C [Pair] Γ) :
    cmd (machineFor p) (branch (prim .lt (pair a (lit n))) yes no) ρ =
      if wrap256 (prod a ρ) < n then cmd (machineFor p) yes ρ else cmd (machineFor p) no ρ := by
  rw [cmd_branch,prod_prim,prod_pair,prod_lit,wrap256_of_lt bound]
  change Sum.elim _ _ (if wrap256 (prod a ρ) < wrap256 n then
    Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt bound]
  split <;> rfl

private theorem decoded_eq (p : Bool) (ρ : Env V Γ) (t : Frontend.Stele.Ty)
    (n : Nat) (bound : n < wordMod) (d : C [Pair] (W :: Γ)) (σ : State) (k : Nat) :
    cmd (machineFor p) (decoded t d) (n,ρ) σ k =
      match Decode.unpack t n with
      | some _ => cmd (machineFor p) d (n,ρ) σ k
      | none => some (.inl (revert p)) := by
  cases t with
  | uint256 => rfl
  | bool | address =>
    rw [decoded,enforce,branch_lt _ _ _ _ (by decide),prod_var]
    rw [show Prelude.All.lookup (P := Val V) (xs := W :: Γ) (a := W) (n,ρ) .here = n from rfl]
    rw [wrap256_of_lt bound,Decode.unpack]
    split
    · rfl
    · exact fail_eq _ _ _ _

private theorem clean {l : Stele.Store} {t n v}
    (ok : ∀ a r ty, l.get? a ≠ some (.storageRef r ty)) (a : String)
    (h : Decode.unpack t n = some v) :
    ∀ b r ty, (l.insert a v).get? b ≠ some (.storageRef r ty) := by
  intro b r ty
  by_cases eq : b = a
  · subst b
    rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert_self]
    cases t <;> rw [Decode.unpack] at h <;> (try split at h) <;> cases h <;> simp
  simpa [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,Ne.symm eq] using ok b r ty

private theorem decodeSound {cd : CallData} (fields : σ.fields = Typed.Lower.callFields cd)
    {src : ContractDecl} {ft : TransitionDecl} (ret : Exit [Pair])
    (valid : Option Stele.Store → Result p → Prop)
    (bad : valid none (.inl (revert p)))
    (done : ∀ {Γ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {l}, Sync s ρ l →
      Names s → (∀ a r ty, l.get? a ≠ some (.storageRef r ty)) →
      ∀ {d}, body src ft.toFunctionDecl ret s = .ok d →
        cmd (machineFor p) d ρ σ k = some out → valid (some l) out)
    (ps : List Param) (off : Nat) (range : off + 32 * ps.length < wordMod)
    {s : Locals Γ} {ρ : Env V Γ} {l : Stele.Store}
    (sync : Sync s ρ l) (names : Names s)
    (aliases : ∀ a r ty, l.get? a ≠ some (.storageRef r ty))
    {d} (el : decodeParams src ft.toFunctionDecl ret ps off s = .ok d)
    (run : cmd (machineFor p) d ρ σ k = some out) :
    valid (Decode.locals cd ps off l) out := by
  induction ps generalizing off Γ l with
  | nil =>
    rw [decodeParams] at el
    exact done sync names aliases el run
  | cons a ps ih =>
    rw [decodeParams] at el
    cases eq : decodeParams src ft.toFunctionDecl ret ps (off+32) (pushVar a s) <;>
      rw [eq] at el <;> cases el
    rw [List.length_cons,Nat.mul_succ] at range
    rw [Decode.locals_cons]
    have bound : cd.word off < wordMod := readBE_lt 32 _
    rw [load_eq fields off (by omega),decoded_eq _ _ _ _ bound] at run
    cases val : Decode.unpack a.ty (cd.word off) with
    | some v =>
      rw [val] at run
      exact ih (off+32) (by omega) (sync.pushVar a ⟨bound,val⟩)
        (names.pushVar a) (clean aliases a.name val) eq run
    | none =>
      rw [val] at run
      cases run
      exact bad

private abbrev Arm := C [Pair] [W,W]

private def arm (src : ContractDecl) (t : TransitionDecl) : Checked Arm :=
  decodeParams src t.toFunctionDecl (.envelope t.returnType .here) t.params 4 []

private def guarded (t : TransitionDecl) (d : Arm) : Arm :=
  if t.params.isEmpty then d else
    branch (prim .lt (pair (var (.there .here)) (lit (4 + 32 * t.params.length)))) fail
      (enforce (prim .lt (pair (var (.there .here)) (lit (Nat.pow 2 255 + 4)))) d)

private def select (n : Nat) (yes no : Arm) : Arm :=
  branch (prim .eq (pair (prim .div (pair (var .here) (lit (Nat.pow 2 224)))) (lit n))) yes no

private def scope (cd : CallData) : Env V [W,W] := (cd.word 0,cd.size,⟨⟩)

private theorem select_eq (p : Bool) (cd : CallData) (n : Nat)
    (bound : n < 2^32) (yes no : Arm) :
    cmd (machineFor p) (select n yes no) (scope cd) =
      if readBE 4 cd.bytes = n then cmd (machineFor p) yes (scope cd)
        else cmd (machineFor p) no (scope cd) := by
  rw [select,cmd_branch]
  simp only [prod_prim,prod_pair,prod_var,prod_lit]
  change Sum.elim _ _ (if wrap256 (wrap256 (cd.word 0) / 2^224) = wrap256 (wrap256 n)
    then Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt (show cd.word 0 < wordMod from readBE_lt 32 _),
    wrap256_idempotent n,wrap256_of_lt (Nat.lt_trans bound (by decide : 2^32 < wordMod))]
  change Sum.elim _ _ (if wrap256 (readBE 32 cd.bytes / 2^224) = n
    then Sum.inr () else Sum.inl ()) = _
  rw [SonatinaExamples.Stele.ABI.selectorOf,
    wrap256_of_lt (Nat.lt_trans (readBE_lt 4 _) (by decide))]
  split <;> rfl

private theorem guarded_eq (p : Bool) (cd : CallData) (len : 4 ≤ cd.size)
    (small : cd.size < wordMod) (t : TransitionDecl) (d : Arm)
    (bound : 4 + 32 * t.params.length < 2^255 + 4) (σ : State) (k : Nat) :
    cmd (machineFor p) (guarded t d) (scope cd) σ k =
      if 4 + 32 * t.params.length ≤ cd.size ∧
          (t.params.isEmpty = true ∨ cd.size < 2^255 + 4) then
        cmd (machineFor p) d (scope cd) σ k else some (.inl (revert p)) := by
  have top : 2^255 + 4 < wordMod := by decide
  have eq : prod (var (A := W) (.there .here)) (scope cd) = cd.size := by rw [prod_var]; rfl
  unfold guarded
  split
  · rename_i empty
    rw [if_pos ⟨by simpa [List.isEmpty_iff.mp empty] using len,.inl empty⟩]
  · rename_i nonempty
    rw [show Nat.pow 2 255 = 2^255 from rfl,enforce,
      branch_lt _ _ _ _ (Nat.lt_trans bound top),branch_lt _ _ _ _ top,eq,wrap256_of_lt small]
    by_cases short : cd.size < 4 + 32 * t.params.length
    · rw [if_pos short,if_neg (fun h => Nat.not_le.mpr short h.1),fail_eq]
    rw [if_neg short]
    by_cases huge : cd.size < 2^255+4
    · rw [if_pos huge, if_pos ⟨Nat.le_of_not_lt short,.inr huge⟩]
    rw [if_neg huge, if_neg (fun h => h.2.elim nonempty huge),fail_eq]

variable {cfg : Stele.Config} {layout : Layout} {c : Stele.ContractDecl} {x : Tx}
  {src : ContractDecl} {st : Storage}

private theorem hit_eq (abi : cfg.externalABI = Stele.defaultExternalCallABI) {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (ing : Ingest.transition t ft.selector = .ok ft) :
    cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
        (Stele.transitionSignature t).paramTypes x.I.calldata =
      if 4 + 32 * ft.params.length ≤ (frameData x.I).size ∧
          (ft.params.isEmpty = true ∨ (frameData x.I).size < 2^255+4) then
        Decode.locals (frameData x.I) ft.params 4 ∅ else none := by
  obtain ⟨_,names,types,_,_⟩ := Ingest.transition_ok ing
  rw [abi,names,show (Stele.transitionSignature t).paramTypes = _ from types]
  exact Decode.calldata x.I ft.params

private theorem hitSound (abi : cfg.externalABI = Stele.defaultExternalCallABI)
    {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (ing : Ingest.transition t ft.selector = .ok ft)
    (hit : Stele.selectorDispatchMsg c x.I.calldata = some t)
    (bound : 4 + 32 * ft.params.length < 2^255 + 4)
    (sim : BodySound cfg c src t ft)
    (len : 4 ≤ (frameData x.I).size)
    (small : (frameData x.I).size < wordMod)
    (perm : p = x.I.perm)
    (store : c.storage ≠ [] → ExactStorage x.I.codeOwner x.σ st x.σ)
    {d} (el : arm src ft = .ok d)
    (run : cmd (machineFor p) (guarded ft d) (scope (frameData x.I))
      (initial x st (!c.storage.isEmpty) (!c.storage.isEmpty)) k = some out) :
    Match x cfg c p out := by
  have dec := hit_eq (x := x) (cfg := cfg) abi ing
  have fail : cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
      (Stele.transitionSignature t).paramTypes x.I.calldata = none →
      Match x cfg c p (.inl (revert p)) := by
    intro err
    cases p <;> exact ⟨_,_,.decodingFailed hit err,.malformed⟩
  rw [guarded_eq p _ len small ft _ bound] at run
  split at run <;> rename_i cond
  · rw [if_pos cond] at dec
    refine decodeSound (cd := frameData x.I) (ft := ft) (src := src) rfl
      (.envelope ft.returnType .here)
      (fun args r => cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
        (Stele.transitionSignature t).paramTypes x.I.calldata = args →
        Match x cfg c p r)
      fail ?_ ft.params 4 (Nat.lt_trans bound (by decide : 2^255 + 4 < wordMod))
      Sync.empty (by simp [Names]) (by simp) el run dec
    intro Γ s ρ l h n a d bodyEq path args
    exact sim x p st l perm store hit args s ρ h n a bodyEq k out path
  · rw [if_neg cond] at dec
    cases run
    exact fail dec

private theorem tableSound (abi : cfg.externalABI = Stele.defaultExternalCallABI)
    (sim : ∀ (t : Stele.TransitionDecl) (ft : TransitionDecl),
      Ingest.transition t ft.selector = .ok ft → Admission.statements ft.body = .ok () →
        BodySound cfg c src t ft)
    (miss : Stele.selectorDispatchMsg c x.I.calldata = none → Match x cfg c p (.inl (revert p)))
    (len : 4 ≤ (frameData x.I).size)
    (small : (frameData x.I).size < wordMod)
    (perm : p = x.I.perm)
    (store : c.storage ≠ [] → ExactStorage x.I.codeOwner x.σ st x.σ)
    {ts ids fs} (rows : Ingest.Rows ts ids fs)
    (eq : Stele.selectorDispatchMsg c x.I.calldata = pick (frameData x.I) ts ids)
    {d} (el : dispatch (arm src) fs = .ok d)
    (run : cmd (machineFor p) d (scope (frameData x.I))
      (initial x st (!c.storage.isEmpty) (!c.storage.isEmpty)) k = some out) :
    Match x cfg c p out := by
  induction rows generalizing d with
  | nil =>
    rw [dispatch] at el
    cases el
    rw [fail_eq] at run
    cases run
    exact miss eq
  | @cons t ft ts ids fs ing sel bound ok _ ih =>
    rw [dispatch] at el
    cases eh : arm src ft <;> rw [eh] at el <;> try contradiction
    rename_i d₁
    cases et : dispatch (arm src) fs <;> rw [et] at el <;> try contradiction
    rename_i d₂
    change Except.ok (ε := SteleError) (select ft.selector (guarded ft d₁) d₂) = _ at el
    cases el
    rw [select_eq _ _ _ sel] at run
    rw [pick] at eq
    split at run <;> rename_i test
    · rw [if_pos ⟨len,test⟩] at eq
      exact hitSound abi ing eq bound (sim _ _ ing ok) len small perm store eh run
    rw [if_neg (fun h => test h.2)] at eq
    exact ih eq et run

private theorem small_miss (cd : CallData) (short : cd.size < 4) (ts : List Stele.TransitionDecl)
    (ids : List Nat) : pick cd ts ids = none := by
  induction ts generalizing ids with
  | nil => cases ids <;> rfl
  | cons t ts ih =>
    cases ids with
    | nil => rfl
    | cons sel ids =>
      rw [pick,if_neg (fun h => Nat.not_le.mpr short h.1)]
      exact ih _

private def start (d : Arm) : C [Pair] [] :=
  call (.inl .calldatasize) unit
    (branch (prim .lt (pair (var .here) (lit 4))) fail
      (call (.inl .calldataload) (lit 0) d))

private theorem start_eq (p : Bool) (d : Arm) (cd : CallData)
    (fields : σ.fields = Typed.Lower.callFields cd) (len : cd.size < wordMod) (k : Nat) :
    cmd (machineFor p) (start d) ⟨⟩ σ k =
      if cd.size < 4 then some (.inl (revert p)) else
        cmd (machineFor p) d (scope cd) σ k := by
  have size : σ.fields.calldatasize = cd.size := by
    rw [fields]; exact wrap256_of_lt len
  have sizeRun : ∀ g : C [Pair] [W],
      cmd (machineFor p) (call (.inl .calldatasize) unit g) ⟨⟩ σ k =
      cmd (machineFor p) g (cd.size,⟨⟩) σ k := by
    intro g
    rw [cmd_call,← size]
    cases p <;> rfl
  rw [start,sizeRun,branch_lt _ _ _ _ (by decide),prod_var]
  rw [show Prelude.All.lookup (P := Val V) (xs := [W]) (a := W)
    (cd.size,⟨⟩) .here = cd.size from rfl,wrap256_of_lt len]
  split
  · exact fail_eq _ _ _ _
  · exact load_eq fields 0 (by decide) _ _ _ _

private theorem runtime_ok {d} (el : elaborateABI src = .ok d) :
    ∃ a, dispatch (arm src) src.transitions = .ok a ∧ (start a).closed = d := by
  unfold elaborateABI runtime at el
  cases v : validate src <;> rw [v] at el <;> try contradiction
  change (dispatch (arm src) src.transitions >>= fun a => Except.ok (start a).closed) = _ at el
  cases eq : dispatch (arm src) src.transitions <;> rw [eq] at el <;> try contradiction
  exact ⟨_,rfl,Except.ok.inj el⟩

private theorem runABI (agree : layout.Agrees cfg c)
    (ing : Ingest.contract c layout.storage layout.selectors = .ok src)
    (adm : admit src = .ok ()) {d} (el : elaborateABI src = .ok d)
    (bodies : ∀ (t : Stele.TransitionDecl) (ft : TransitionDecl),
      Ingest.transition t ft.selector = .ok ft → Admission.statements ft.body = .ok () →
      BodySound cfg c src t ft)
    (small : (frameData x.I).size < wordMod)
    (perm : p = x.I.perm)
    (store : c.storage ≠ [] → ExactStorage x.I.codeOwner x.σ st x.σ)
    (run : d.eval (ElgotModel.fuel (machineFor p) ops) ⟨⟩
      (initial x st (!c.storage.isEmpty) (!c.storage.isEmpty)) k = some out) :
    Match x cfg c p out := by
  obtain ⟨a,he,rfl⟩ := runtime_ok el
  obtain ⟨fb,rc,_⟩ := Ingest.contract_ok ing
  have rows := Ingest.rows ing adm
  have eq := Layout.dispatch agree rows.bounds x.I
  have miss : Stele.selectorDispatchMsg c x.I.calldata = none →
      Match x cfg c p (.inl (revert p)) := by
    intro none
    cases p <;> exact ⟨_,_,.noMatch (noFallback fb rc none),.unmatched⟩
  rw [cmd_closed,start_eq _ _ _ rfl small] at run
  split at run <;> rename_i short
  · cases run
    exact miss (eq.trans (small_miss _ short _ _))
  exact tableSound agree.2.2.1 bodies miss (Nat.le_of_not_lt short) small perm store rows eq he run

/-- Finite simulation of the entire ABI boundary. A body certificate is
independent of the selector search, the number of preceding transitions,
and the type and arity of arguments. -/
theorem abi (agree : layout.Agrees cfg c)
    (ing : Ingest.contract c layout.storage layout.selectors = .ok src)
    (adm : admit src = .ok ()) {d} (el : elaborateABI src = .ok d)
    (bodies : ∀ (t : Stele.TransitionDecl) (ft : TransitionDecl),
      Ingest.transition t ft.selector = .ok ft → Admission.statements ft.body = .ok () →
      BodySound cfg c src t ft) :
    if c.storage.isEmpty then Passive cfg c d else Stored cfg c d := by
  split
  · rename_i empty
    intro x small
    split
    · rename_i mutable
      intro k out run
      have pass := runABI (p := true) (st := fun _ => 0) (k := k) (out := out)
        agree ing adm el bodies (x.size small) mutable.symm
        (fun h => False.elim (h (List.isEmpty_iff.mp empty)))
      simp only [empty,Bool.not_true,Match,↓reduceIte] at pass
      exact pass run
    · rename_i staticCall
      intro k out run
      have pass := runABI (p := false) (st := fun _ => 0) (k := k) (out := out)
        agree ing adm el bodies (x.size small) (Bool.eq_false_iff.mpr staticCall).symm
        (fun h => False.elim (h (List.isEmpty_iff.mp empty)))
      simp only [empty,Bool.not_true,Match,↓reduceIte] at pass
      exact pass run
  rename_i nonempty
  have used := Bool.eq_false_iff.mpr nonempty
  intro x small st hst
  split
  · rename_i mutable
    intro k out run
    have pass := runABI (p := true) (st := st) (k := k) (out := out)
      agree ing adm el bodies (x.size small) mutable.symm (fun _ => hst)
    simp only [used,Bool.not_false,Match,Bool.false_eq_true,↓reduceIte] at pass
    exact pass run
  · rename_i staticCall
    intro k out run
    have pass := runABI (p := false) (st := st) (k := k) (out := out)
      agree ing adm el bodies (x.size small) (Bool.eq_false_iff.mpr staticCall).symm
      (fun _ => hst)
    simp only [used,Bool.not_false,Match,Bool.false_eq_true,↓reduceIte] at pass
    exact pass run

end SteleBridge.Elab
