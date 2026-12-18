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

/-- A transition decoder has a fixed calldata source and postcondition.
Only the parameter suffix, offset and local frame change while decoding. -/
private structure DecodeSpec (Store : Type) (p : Bool) where
  cd : CallData
  src : ContractDecl
  ft : TransitionDecl
  imms : Store
  valid : Option Store → Result p → Prop

private def DecodeSpec.Ready (spec : DecodeSpec Stele.Store p)
    (σ : State) (k : Nat) (out : Result p) : Prop :=
  σ.fields = Typed.Lower.callFields spec.cd ∧
  spec.valid none (.inl (revert p)) ∧
  ∀ {Γ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {l : Stele.Store},
    Decoded s ρ l spec.imms →
    ∀ {d}, body spec.src spec.ft.toFunctionDecl (.envelope spec.ft.returnType .here) s = .ok d →
      cmd (machineFor p) d ρ σ k = some out → spec.valid (some l) out

private structure Parameters where
  remaining : List Param
  off : Nat
  publicNames : ∀ a ∈ remaining, secret a.name = false
  range : off + 32 * remaining.length < wordMod

private theorem decodeSound (spec : DecodeSpec Stele.Store p) (ready : spec.Ready σ k out)
    (params : Parameters) {s : Locals Γ} {ρ : Env V Γ} {l : Stele.Store}
    (decoded : Decoded s ρ l spec.imms)
    (path : ∃ d, decodeParams spec.src spec.ft.toFunctionDecl (.envelope spec.ft.returnType .here)
      params.remaining params.off s = .ok d ∧ cmd (machineFor p) d ρ σ k = some out) :
    spec.valid (Decode.locals spec.cd params.remaining params.off l) out := by
  obtain ⟨ps,off,pub,range⟩ := params
  obtain ⟨fields,bad,done⟩ := ready
  dsimp only at path ⊢
  induction ps generalizing off Γ l with
  | nil =>
    obtain ⟨d,el,run⟩ := path
    rw [decodeParams] at el
    exact done decoded el run
  | cons a ps ih =>
    obtain ⟨d,el,run⟩ := path
    obtain ⟨⟨sync,names⟩,aliases⟩ := decoded
    rw [decodeParams] at el
    cases eq : decodeParams spec.src spec.ft.toFunctionDecl (.envelope spec.ft.returnType .here)
        ps (off+32) (pushVar a s) <;>
      rw [eq] at el <;> cases el
    rw [List.length_cons,Nat.mul_succ] at range
    rw [Decode.locals_cons]
    have bound : spec.cd.word off < wordMod := readBE_lt 32 _
    rw [load_eq fields off (by omega),decoded_eq _ _ _ _ bound] at run
    cases val : Decode.unpack a.ty (spec.cd.word off) with
    | some v =>
      rw [val] at run
      exact ih ⟨⟨sync.pushVar a ⟨bound,val⟩ (pub _ (by simp)), names.pushVar a⟩,
        clean aliases a.name val⟩ (off+32) (fun b h => pub b (List.mem_cons_of_mem _ h))
        (by omega) ⟨_,eq,run⟩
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

private theorem guarded_eq (p : Bool) (cd : CallData) (size : 4 ≤ cd.size ∧ cd.size < wordMod) (t : TransitionDecl) (d : Arm)
    (bound : 4 + 32 * t.params.length < 2^255 + 4) (σ : State) (k : Nat) :
    cmd (machineFor p) (guarded t d) (scope cd) σ k =
      if 4 + 32 * t.params.length ≤ cd.size ∧
          (t.params.isEmpty = true ∨ cd.size < 2^255 + 4) then
        cmd (machineFor p) d (scope cd) σ k else some (.inl (revert p)) := by
  obtain ⟨len,small⟩ := size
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
  {src : ExtendedDecl} {imms : Stele.Store}

private theorem hit_eq (abi : cfg.externalABI.decodeCalldata? = Stele.defaultExternalCallABI.decodeCalldata?) {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (ing : Ingest.transitionIn (bindings src) t ft.selector = .ok ft) :
    cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
        (Stele.transitionSignature t).paramTypes x.I.calldata =
      if 4 + 32 * ft.params.length ≤ (frameData x.I).size ∧
          (ft.params.isEmpty = true ∨ (frameData x.I).size < 2^255+4) then
        Decode.locals (frameData x.I) ft.params 4 ∅ else none := by
  obtain ⟨_,names,types,_,_⟩ := Ingest.transition_ok ing
  rw [abi,names,show (Stele.transitionSignature t).paramTypes = _ from types]
  exact Decode.calldata x.I ft.params

/-- Shared obligations for the selector search, fallback and receive paths. -/
private def DispatchSpec (cfg : Stele.Config) (c : Stele.ContractDecl) (src : ExtendedDecl)
    (imms : Stele.Store) (x : Tx) (p : Bool) : Prop :=
  cfg.externalABI.decodeCalldata? = Stele.defaultExternalCallABI.decodeCalldata? ∧ Bodies cfg c src imms ∧
  (frameData x.I).size < wordMod ∧ p = x.I.perm

/-- A validated row remains sound when selected at any position in the table. -/
private def Accepted (src : ExtendedDecl) (t : Stele.TransitionDecl) (ft : TransitionDecl) :=
  Ingest.transitionIn (bindings src) t ft.selector = .ok ft ∧
  Admission.statementsIn (bindings src) ft.body = .ok () ∧
  4 + 32 * ft.params.length < 2^255 + 4 ∧ ∀ a ∈ ft.params, secret a.name = false

private theorem hitSound (spec : DispatchSpec cfg c src imms x p)
    {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (row : Accepted src t ft)
    (hit : Stele.selectorDispatchMsg c x.I.calldata = some t)
    (len : 4 ≤ (frameData x.I).size)
    {d} (el : arm src.toContractDecl ft = .ok d)
    (run : cmd (machineFor p) (guarded ft d) (scope (frameData x.I))
      (initial x imms) k = some out) :
    Match x cfg c imms p out := by
  obtain ⟨abi,bodies,small,perm⟩ := spec
  obtain ⟨ing,ok,bound,pub⟩ := row
  have dec := hit_eq (x := x) (cfg := cfg) abi ing
  have fail : cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
      (Stele.transitionSignature t).paramTypes x.I.calldata = none →
      Match x cfg c imms p (.inl (revert p)) := by
    intro err
    cases p <;> exact ⟨_,_,.decodingFailed hit err,.malformed⟩
  rw [guarded_eq p _ ⟨len,small⟩ ft _ bound] at run
  split at run <;> rename_i cond
  · rw [if_pos cond] at dec
    let decoder : DecodeSpec Stele.Store p := ⟨frameData x.I, src.toContractDecl, ft, imms,
      fun args r => cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
        (Stele.transitionSignature t).paramTypes x.I.calldata = args →
        Match x cfg c imms p r⟩
    have ready : decoder.Ready (initial x imms) k out := by
      refine ⟨rfl,fail,?_⟩
      intro Γ s ρ l decoded d bodyEq path args
      exact bodies t ft ing ok x p l perm (fun exec => .intro hit rfl args rfl exec)
        decoded bodyEq k out path
    exact decodeSound decoder ready
      ⟨ft.params,4,pub,Nat.lt_trans bound (by decide : 2^255 + 4 < wordMod)⟩
      ⟨⟨Sync.empty,by simp [Names]⟩,by simp⟩ ⟨_,el,run⟩ dec
  · rw [if_neg cond] at dec
    cases run
    exact fail dec

private theorem tableSound (entry : DispatchSpec cfg c src imms x p ∧ 4 ≤ (frameData x.I).size)
    {otherwise : Arm}
    (miss : Stele.selectorDispatchMsg c x.I.calldata = none →
      cmd (machineFor p) otherwise (scope (frameData x.I)) (initial x imms) k = some out →
      Match x cfg c imms p out)
    {ts ids fs} (rows : Ingest.Rows (bindings src) ts ids fs)
    (eq : Stele.selectorDispatchMsg c x.I.calldata = pick (frameData x.I) ts ids)
    {d} (el : dispatch (arm src.toContractDecl) fs otherwise = .ok d)
    (run : cmd (machineFor p) d (scope (frameData x.I))
      (initial x imms) k = some out) :
    Match x cfg c imms p out := by
  obtain ⟨spec,len⟩ := entry
  induction rows generalizing d with
  | nil =>
    rw [dispatch] at el
    cases el
    exact miss eq run
  | @cons t ft ts ids fs ing sel bound pub ok _ ih =>
    rw [dispatch] at el
    cases eh : arm src.toContractDecl ft <;> rw [eh] at el <;> try contradiction
    rename_i d₁
    cases et : dispatch (arm src.toContractDecl) fs otherwise <;> rw [et] at el <;> try contradiction
    rename_i d₂
    change Except.ok (ε := SteleError) (select ft.selector (guarded ft d₁) d₂) = _ at el
    cases el
    rw [select_eq _ _ _ sel] at run
    rw [pick] at eq
    split at run <;> rename_i test
    · rw [if_pos ⟨len,test⟩] at eq
      exact hitSound spec ⟨ing,ok,bound,pub⟩ eq len eh run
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

private theorem missing (p : Bool) (miss : Stele.dispatchMsg c x.I.calldata = none) :
    Match x cfg c imms p (.inl (revert p)) := by
  cases p <;> exact ⟨_,_,.noMatch miss,.unmatched⟩

private theorem handlerSound {t : Stele.TransitionDecl} {f : FunctionDecl}
    (spec : DispatchSpec cfg c src imms x p)
    (handler : Ingest.transitionIn (bindings src) t 0 = .ok ⟨f,0⟩ ∧
      f.params = [] ∧ f.returnType = none ∧ Admission.statementsIn (bindings src) f.body = .ok ())
    (call : Invoke x cfg c imms ∅ t)
    {d} (el : noArgs (Γ := Γ) src.toContractDecl (some f) = .ok d)
    {ρ} (run : cmd (machineFor p) d ρ (initial x imms) k = some out) :
    Match x cfg c imms p out := by
  obtain ⟨ing,ps,ret,ok⟩ := handler
  have bodyEq : body src.toContractDecl f (.envelope f.returnType .here) ([] : Locals Γ) = .ok d := by
    rw [ret]
    simp only [noArgs, ps, ret, List.isEmpty, Option.isNone, Bool.and_self, ↓reduceIte,
      pure_bind] at el
    exact el
  exact spec.2.1 t ⟨f,0⟩ ing ok x p ∅ spec.2.2.2 call (ρ := ρ)
    ⟨⟨Sync.empty,by simp [Names]⟩,by simp⟩ bodyEq k out run

private theorem fallbackSound (spec : DispatchSpec cfg c src imms x p)
    (miss : Stele.selectorDispatchMsg c x.I.calldata = none)
    (rc : Stele.receiveDispatchMsg c x.I.calldata = none)
    (fb : Ingest.Handler (bindings src) c.fallback src.fallback)
    {d} (el : noArgs (Γ := Γ) src.toContractDecl src.fallback = .ok d)
    {ρ} (run : cmd (machineFor p) d ρ (initial x imms) k = some out) :
    Match x cfg c imms p out := by
  generalize fallback : c.fallback = t at fb
  generalize src.fallback = f at fb el
  cases fb with
  | none =>
    cases el
    rw [fail_eq] at run
    cases run
    exact missing _ (by simp [Stele.dispatchMsg, miss, rc, fallback])
  | some ing ps ty fps fty ok =>
    refine handlerSound spec ⟨ing,fps,fty,ok⟩ ?_ el run
    intro r exec
    exact .fallback miss rc fallback (by rw [ps]; rfl)
      (by simp [Stele.fallbackReturnConvention, ps, ty]) rfl exec

private abbrev Short := C [Pair] [W]

private def chooseShort (c : ContractDecl) (f : Option FunctionDecl) (short : Short) :
    Checked Short :=
  match f with
  | some t => do
    let yes ← noArgs (Γ := [W]) c (some t)
    pure (branch (L := L) (prim .iszero (var .here)) yes short)
  | none => pure short

private theorem receive_eq (p : Bool) (yes no : Short) (cd : CallData) (len : cd.size < wordMod) :
    cmd (machineFor p) (branch (prim .iszero (var .here)) yes no) (cd.size,⟨⟩) =
      if cd.size = 0 then cmd (machineFor p) yes (cd.size,⟨⟩)
        else cmd (machineFor p) no (cd.size,⟨⟩) := by
  rw [cmd_branch,prod_prim,prod_var]
  change Sum.elim _ _ (if wrap256 cd.size = 0 then Sum.inr () else Sum.inl ()) = _
  rw [wrap256_of_lt len]
  split <;> rfl

private theorem msgSize (x : Tx) : (frameData x.I).size = x.I.calldata.size := by
  change x.I.calldata.data.toList.length = _
  rw [Array.length_toList]
  rfl

private theorem shortSound (spec : DispatchSpec cfg c src imms x p)
    (miss : Stele.selectorDispatchMsg c x.I.calldata = none)
    (rc : Ingest.Handler (bindings src) c.receive src.receive)
    (fb : Ingest.Handler (bindings src) c.fallback src.fallback)
    {d s} (early : noArgs (Γ := [W]) src.toContractDecl src.fallback = .ok s)
    (el : chooseShort src.toContractDecl src.receive s = .ok d)
    (run : cmd (machineFor p) d ((frameData x.I).size,⟨⟩) (initial x imms) k = some out) :
    Match x cfg c imms p out := by
  generalize recv : c.receive = t at rc
  generalize src.receive = f at rc el
  cases rc with
  | none =>
    cases el
    exact fallbackSound spec miss (by simp [Stele.receiveDispatchMsg, recv]) fb early run
  | @some t f ing ps ty fps fty ok =>
    rw [chooseShort] at el
    cases hf : noArgs (Γ := [W]) src.toContractDecl (some f) <;> rw [hf] at el <;> try contradiction
    cases el
    rw [receive_eq _ _ _ _ spec.2.2.1] at run
    split at run <;> rename_i cond <;> rw [msgSize] at cond
    · refine handlerSound spec ⟨ing,fps,fty,ok⟩ ?_ hf run
      intro r exec
      rw [ty]
      exact .receive (by simp [Stele.receiveDispatchMsg, cond, recv]) ps ty rfl exec
    exact fallbackSound spec miss (by simp [Stele.receiveDispatchMsg, cond]) fb early run

private def start (early : Short) (d : Arm) : C [Pair] [] :=
  call (.inl .calldatasize) unit
    (branch (prim .lt (pair (var .here) (lit 4))) early
      (call (.inl .calldataload) (lit 0) d))

private theorem start_eq (p : Bool) (early : Short) (d : Arm) (cd : CallData)
    (fields : σ.fields = Typed.Lower.callFields cd) (len : cd.size < wordMod) (k : Nat) :
    cmd (machineFor p) (start early d) ⟨⟩ σ k =
      if cd.size < 4 then cmd (machineFor p) early (cd.size,⟨⟩) σ k else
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
  · rfl
  · exact load_eq fields 0 (by decide) _ _ _ _

private theorem bindOK {α β : Type} {e : Checked α} {f : α → Checked β} {y}
    (h : (e >>= f) = .ok y) : ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e with
  | error => cases h
  | ok x => exact ⟨_,rfl,h⟩

private theorem handlerNone {b t f} (h : Ingest.Handler b t f) (none : f.isNone = true) :
    t = Option.none := by cases h <;> first | rfl | cases none

private theorem noRows {b ts ids fs} (rows : Ingest.Rows b ts ids fs)
    (empty : fs.isEmpty = true) (cd : CallData) : pick cd ts ids = none := by
  cases rows <;> first | rfl | cases empty

private theorem runABI (agree : layout.Agrees cfg c)
    (ing : Ingest.extended layout c = .ok src)
    (adm : admitExtended src = .ok ()) {d} (el : elaborateExtended src = .ok d)
    (bodies : Bodies cfg c src imms)
    (small : (frameData x.I).size < wordMod)
    (perm : p = x.I.perm)
    (run : d.eval (ElgotModel.fuel (machineFor p) ops) ⟨⟩
      (initial x imms) k = some out) :
    Match x cfg c imms p out := by
  have spec : DispatchSpec cfg c src imms x p := ⟨agree.2.2.1.1,bodies,small,perm⟩
  obtain ⟨rc,fb⟩ := Ingest.handlers ing adm
  have rows := Ingest.rows ing adm
  have eq := Layout.dispatch agree rows.bounds x.I
  unfold elaborateExtended at el
  obtain ⟨_,_,el⟩ := bindOK el
  obtain ⟨_,_,el⟩ := bindOK el
  obtain ⟨_,_,el⟩ := bindOK el
  by_cases empty : (src.transitions.isEmpty && src.fallback.isNone && src.receive.isNone) = true
  · rw [if_pos empty] at el
    simp only [Bool.and_eq_true] at empty
    cases el
    rw [cmd_closed,fail_eq] at run
    cases run
    exact missing _ (noFallback (handlerNone fb empty.1.2) (handlerNone rc empty.2)
      (eq.trans (noRows rows empty.1.1 _)))
  · rw [if_neg empty] at el
    simp only [pure_bind] at el
    obtain ⟨short,hs,el⟩ := bindOK el
    have pickShort : (do
        let early ← chooseShort src.toContractDecl src.receive short
        let fb ← noArgs (Γ := [W,W]) src.toContractDecl src.fallback
        let a ← dispatch (arm src.toContractDecl) src.transitions fb
        pure (start early a).closed) = .ok d := by
      cases e : src.receive <;> rw [e] at el <;> simp only [chooseShort, pure_bind, bind_assoc] <;> exact el
    obtain ⟨early,he,el⟩ := bindOK pickShort
    obtain ⟨defaultArm,hf,el⟩ := bindOK el
    obtain ⟨a,ha,el⟩ := bindOK el
    change Except.ok (ε := SteleError) (start early a).closed = .ok d at el
    cases el
    rw [cmd_closed,start_eq _ _ _ _ rfl small] at run
    split at run <;> rename_i shortLen
    · exact shortSound spec (eq.trans (small_miss _ shortLen _ _)) rc fb hs he run
    have len := Nat.le_of_not_lt shortLen
    refine tableSound ⟨spec,len⟩ ?_ rows eq ha run
    intro miss
    rw [msgSize] at len
    exact fallbackSound spec miss (by rw [Stele.receiveDispatchMsg, if_neg (by omega)]) fb hf

/-- The ABI theorem covers all three entry paths. A matching selector
commits to its decoder, even if decoding subsequently fails. -/
theorem abi (agree : layout.Agrees cfg c)
    (ing : Ingest.extended layout c = .ok src)
    (adm : admitExtended src = .ok ()) {d} (el : elaborateExtended src = .ok d)
    (bodies : Bodies cfg c src imms) : Stored cfg c d imms := by
  intro x small
  split
  · rename_i enabled
    intro k out run
    exact runABI (p := true) (k := k) (out := out) agree ing adm el bodies
      (x.size small) enabled.symm run
  · rename_i disabled
    intro k out run
    exact runABI (p := false) (k := k) (out := out) agree ing adm el bodies
      (x.size small) (Bool.eq_false_iff.mpr disabled).symm run

end SteleBridge.Elab
