import SteleBridge.Basic
import SteleBridge.Ingested

/-! # Verified scalar procedure boundaries

The internal ABI has one input and one output register. A leaf may perform
arbitrary pure acyclic control flow and revert. Entry and return preserve the
caller's world and private scope in both permission modes. -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd prod)

namespace Invoke
open Relational (Out)

variable {X Y : Type} {p : Bool}

private def carry (p : Bool) (s : State) : Out Unit Unit X → Out State (Stop p) X
  | .inl _ => .inl (revert p)
  | .inr (x,_) => .inr (x,s)

private def Projects (p : Bool) (x : Fuel.Run Unit Unit X)
    (y : Fuel.Run State (Stop p) X) : Prop :=
  ∀ s k, y s k = (x () k).map (carry p s)

private theorem bindStep {a : Fuel.Run Unit Unit X} {b : Fuel.Run State (Stop p) X}
    {f : X → Fuel.Run Unit Unit Y} {g : X → Fuel.Run State (Stop p) Y}
    (h : Projects p a b) (k : ∀ x, Projects p (f x) (g x)) :
    Projects p (Fuel.bind a f) (Fuel.bind b g) := by
  intro s i
  change (b s i).bind _ = ((a () i).bind _).map _
  rw [h]
  rcases a () i with _|(_|⟨x,⟨⟩⟩)
  · rfl
  · rfl
  · exact k x s i

private abbrev base := ElgotModel.fuel Procedure.machine Procedure.ops
private abbrev target (p : Bool) := ElgotModel.fuel (machineFor p) ops

mutual
  private theorem consumer (p : Bool) : {A : Sequent.Ty Unit} → {Δ Γ Ω : Ctx Unit} → (j : Thin Δ Ω) →
      (c : Consumer Leaf A Γ Δ) → c.isAcyclic → (ρ : Env V Γ) → (x : Val V A) →
      Projects p (c.evalIn base j ρ x) ((c.mapSig Procedure.includeOp).evalIn (target p) j ρ x)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => fun _ _ => rfl
    | _, _, _, _, j, .muTilde d, ha, ρ, x => command p j d ha ⟨x,ρ⟩
    | _, _, _, _, j, .drop d, ha, ρ, _ => command p j d ha ρ
    | _, _, _, _, j, .splitBoth d, ha, ρ, x => command p j d ha (x.1,x.2,ρ)
    | _, _, _, _, j, .splitFst d, ha, ρ, x => command p j d ha (x.1,ρ)
    | _, _, _, _, j, .splitSnd d, ha, ρ, x => command p j d ha (x.2,ρ)
    | _, _, _, _, _, .loop .., h, _, _ => False.elim h
    | _, _, _, _, j, .caseSum l w u r, ha, ρ, x => by
      cases x with
      | inl a => exact consumer p (u.thinLeft.comp j) l ha.1 (w.split ρ).1 a
      | inr b => exact consumer p (u.thinRight.comp j) r ha.2 (w.split ρ).2 b

  private theorem command (p : Bool) : {Δ Γ Ω : Ctx Unit} → (j : Thin Δ Ω) → (d : Command Leaf Γ Δ) →
      d.isAcyclic → (ρ : Env V Γ) →
      Projects p (d.evalIn base j ρ) ((d.mapSig Procedure.includeOp).evalIn (target p) j ρ)
    | _, _, _, j, .cut x w k, ha, ρ => by
      rw [Command.mapSig,Command.evalIn,Command.evalIn,Producer.eval_mapSig]
      exact consumer p j k ha (w.split ρ).2 _
    | _, _, _, j, .join d w u k, ha, ρ => by
      refine bindStep (command p (.keep (u.thinLeft.comp j)) d ha.1 (w.split ρ).1) ?_
      rintro (a|b)
      · exact consumer p (u.thinRight.comp j) k ha.2 (w.split ρ).2 a
      · exact fun _ _ => rfl
    | _, _, _, _, .perform o _ _ _, _, _ => by
      cases o
      cases p <;> exact fun _ _ => rfl
end

theorem outcome (p : Bool) (s : State) (f : Procedure) (x : Nat) :
    ∃ k, cmd (machineFor p) f.lifted (x,⟨⟩) s k =
      some (CallTable.exit (f.respond x (revert p) s)) := by
  obtain ⟨k,h⟩ := (f.body.term.relIffFuelIn _ _ _ _ _ _).mp ⟨f.path x⟩
  refine ⟨k,?_⟩
  change (f.body.term.mapSig Procedure.includeOp).evalIn (target p) f.body.thinΔ
    (f.body.thinΓ.select (x,⟨⟩)) s k = _
  rw [command p _ f.body.term f.finite _ s k,h]
  unfold Procedure.respond
  cases f.result x <;> rfl

variable {u : Site} {f : Entry} {name : String}

private theorem proc_ok {q : Stele.FunctionDecl} (h : Ingest.procedure q = .ok f) :
    f.name = q.name ∧ f.nonpayable = false ∧ (∃ t, q.params = [⟨f.arg.name,t⟩]) ∧
    ∃ xs, Ingest.block q.body = .ok xs ∧ Admission.statements xs = .ok () ∧
      Internal.procedure {} f.arg f.ret xs = .ok f.code := by
  unfold Ingest.procedure at h
  generalize hp : q.params = ps at h
  rcases ps with _|⟨param,_|_⟩ <;> try contradiction
  generalize ht : q.returnType = ts at h
  rcases ts with _|⟨ty,_|_⟩ <;> try contradiction
  dsimp only at h
  change (do
    let arg ← Ingest.localType param.ty
    let ret ← Ingest.localType ty
    let body ← Ingest.block q.body
    Admission.statements body
    match Internal.procedure {} ⟨param.name,arg⟩ ret body with
    | .ok p => return ⟨q.name,⟨param.name,arg⟩,ret,p,false,none⟩
    | .error _ => throw "cannot verify internal procedure") = Except.ok f at h
  obtain ⟨arg,_,h⟩ := Ingest.bind_ok h
  obtain ⟨ret,_,h⟩ := Ingest.bind_ok h
  obtain ⟨xs,hx,h⟩ := Ingest.bind_ok h
  obtain ⟨⟨⟩,ha,h⟩ := Ingest.bind_ok h
  split at h <;> try contradiction
  rename_i p ok
  cases h
  exact ⟨rfl,rfl,⟨param.ty,rfl⟩,xs,hx,ha,ok⟩

private theorem find {qs : List Stele.FunctionDecl} {fs : List Entry}
    (h : qs.mapM Ingest.procedure = .ok fs) (m : fs.find? (·.name == name) = some f) :
    ∃ q, Ingest.procedure q = .ok f ∧ Stele.lookupFunction? qs name = some q.toCallable := by
  induction qs generalizing fs with
  | nil => cases h; cases m
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a,ha,h⟩ := Ingest.bind_ok h
    obtain ⟨as,tail,h⟩ := Ingest.bind_ok h
    cases h
    simp only [List.find?_cons,(proc_ok ha).1] at m
    rw [Stele.lookupFunction?]
    split at m
    · rename_i yes
      rw [if_pos (beq_iff_eq.mp yes)]
      cases m
      exact ⟨_,ha,rfl⟩
    · rename_i no
      rw [if_neg (beq_eq_false_iff_ne.mp no)]
      exact ih tail m

private abbrev finish (ret : RTy) : Exit [W] := .result (.word ret) .here

private theorem elaborated {arg : Param} {ret : RTy} {xs : List Stmt} {p : Procedure}
    (h : Internal.procedure {} arg ret xs = .ok p) :
    (stmts {} xs).run (pushVar (.ofLocal arg) (Γ := []) []) (finish ret) .outside (done (finish ret)) =
      .ok p.lifted := by
  change ((stmts {} xs).run (pushVar (.ofLocal arg) (Γ := []) []) (finish ret) .outside (done (finish ret))
    >>= Internal.procedure.ofTerm) = _ at h
  cases hd : (stmts {} xs).run (pushVar (.ofLocal arg) (Γ := []) []) (finish ret) .outside
      (done (finish ret)) <;> rw [hd] at h
  · cases h
  rename_i d
  change Internal.procedure.ofTerm d = _ at h
  rw [Internal.procedure.ofTerm] at h
  cases e : Procedure.extract d <;> rw [e] at h <;> cases h
  rename_i y
  rw [y.property]

/-- The caller and the callee have different scopes. The latter cannot
capture storage, caller locals, or another function reference. -/
noncomputable def localSite (u : Site) : Site :=
  { u with
    b := {}
    methods := by intro m h; cases h
    slots := []
    cells := by intro name v h; cases h
    temporary := by intro v h; cases h
    procedures := fun h => (h rfl).elim
    declaration := by intro d h; cases h }

def Ready (u : Site) : Prop :=
  ∀ {name f}, u.b.procedures.find? (·.name == name) = some f →
    f.nonpayable = false ∧ ∃ target, Stele.lookupCallable? u.c name = some target ∧
      ∀ {l e t x v}, Aligned u l e t → Represents f.arg.ty x v →
        ∃ locals, Stele.bindParams? target.params [v] = some locals ∧
          let exec := Stele.ExecFuncBody u.cfg { u.fr l with locals } e target.body
          match f.code.result x with
          | .inl _ => exec .reverted
          | .inr (y,_) => ∃ fr e' z, exec (.returned fr e' (some [z])) ∧
              Aligned u l e' t ∧ Represents f.ret y z

private theorem enter {l e t} (a : Aligned u l e t) :
    Aligned (localSite u) ⟨∅,l.imms⟩ e t := by
  refine ⟨?_,a.env,a.fields,a.hash,a.store,(by intro h; cases h),?_,a.input,fun ne => (ne rfl).elim⟩
  · intro n r v; simp
  · intro _ d h; cases h

private theorem restore {l e t l' e'} (a : Aligned u l e t) (b : Aligned (localSite u) l' e' t) :
    Aligned u l e' t :=
  ⟨a.clean,b.env,a.fields,a.hash,b.store,a.immutable,a.readImm,b.input,a.procedures⟩

def LocalBodies (u : Site) : Prop :=
  ∀ xs {ys}, Ingest.block xs = .ok ys → Admission.statements ys = .ok () →
    Correct (localSite u) (stmts {} ys) (Seq (localSite u) xs)

theorem ready (bodies : LocalBodies u) : Ready u := by
  intro n p lookup
  have h : u.b.procedures ≠ [] := by
    intro h; rw [h] at lookup; cases lookup
  obtain ⟨q,ing,sel⟩ := find (u.procedures h) lookup
  obtain ⟨_,pay,⟨ty,params⟩,xs,hx,adm,ok⟩ := proc_ok ing
  refine ⟨pay,q.toCallable,?_,?_⟩
  · rw [Stele.lookupCallable?,sel]
  intro l e t x v align rep
  let empty : Data := ⟨∅,l.imms⟩
  let callee := empty.insert p.arg.name v
  refine ⟨callee.locals,?_,?_⟩
  · change Stele.bindParams? q.params [v] = _
    rw [params]; rfl
  have loc : Aligned (localSite u) callee e t := (enter align).insert rep p.arg.name
  have sync : Sync (Γ := []) [] ⟨⟩ empty := by intro _ m; cases m
  obtain ⟨k,run⟩ := outcome u.p t p.code x
  obtain ⟨r,ex,post⟩ := bodies q.body hx adm loc True.intro
    (sync.pushVar p.arg rep)
    (finish p.ret) .outside (done (finish p.ret)) (elaborated ok)
    (out := CallTable.exit (p.code.respond x (revert u.p) t)) (fuel := k) run
  unfold Procedure.respond at post
  cases result : p.code.result x with
  | inl z =>
    rw [result] at post
    change Post (localSite u) callee (stmts {} xs).changes (finish p.ret) (done (finish p.ret)) k .outside r (.inl (revert (localSite u).p)) at post
    generalize eq : revert (localSite u).p = stopped at post
    cases post with
    | normal _ _ _ tail => cases tail
    | reverted => exact Stele.ExecFuncBody.execBlockRevert ex
    | forbidden hp =>
      have f : revert u.p ≠ violation u.p := by
        change u.p = false at hp
        rw [hp]
        exact Bool.false_ne_true
      exact (f eq).elim
  | inr z =>
    rcases z with ⟨y,⟨⟩⟩
    rw [result] at post
    cases post with
    | normal _ _ _ tail => cases tail
    | returned b delivered =>
      obtain ⟨z,rfl,rep'⟩ := delivered
      exact ⟨_,_,z,Stele.ExecFuncBody.execBlockRet ex,restore align b,rep'⟩

theorem indexed {fs : List Entry} (lookup : fs.find? (·.name == name) = some f) :
    ∃ i, findEntry name fs = some (i,f) ∧ fs.get i = f := by
  induction fs with
  | nil => cases lookup
  | cons x xs ih =>
    rw [List.find?_cons] at lookup
    rw [findEntry]
    split at lookup
    · rename_i h
      rw [if_pos h]
      cases lookup
      exact ⟨_,rfl,rfl⟩
    · rename_i h
      obtain ⟨i,e,k⟩ := ih lookup
      rw [if_neg (by simp [h]),e]
      exact ⟨i.succ,rfl,k⟩

theorem callEntry_ok {pre : Assume} {arg : Eval} {e : Stele.Expr}
    (lib : Ready u) (lookup : u.b.procedures.find? (·.name == name) = some f)
    {idx : Fin u.b.procedures.length} (atIndex : u.b.procedures.get idx = f)
    (read : Reads u arg e pre) (dest : String) :
    Correct u (callEntry idx f arg dest) (S u (.internalCall name [e] dest)) pre := by
  intro l world t align valid Γ Δ s ρ sync exit ctrl k d fuel out hc run
  rcases word_ok read align valid sync (Δ := Δ) (fun j b a => do
      Internal.check f.arg.ty b
      let body ← k (pushVar ⟨.localVar dest,f.ret⟩ (Internal.shift j s))
      return Sonatina.Frontend.call (.inr (.inr (.extra (.call (.call idx))))) a body)
    hc run with
    ⟨eq,rfl⟩ | ⟨Γ₁,j,b,a,d',ρ',x,ok,sel,eq,rep,path⟩
  · refine ⟨_,.internalCallArgsRevert ?_,.reverted⟩
    simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind]
  cases ch : Internal.check f.arg.ty b <;> rw [ch] at ok
  · cases ok
  rw [← goodCheck ch] at rep
  cases tail : k (pushVar ⟨.localVar dest,f.ret⟩ (Internal.shift j s)) <;> rw [tail] at ok <;> cases ok
  rw [Builder.cmd_call] at path
  have req : machineFor u.p (⟨.inr (.inr (.extra (.call (.call idx)))),prod a ρ'⟩,t) =
      f.code.respond (prod a ρ') (revert u.p) t := by
    have existsEntry : u.b.procedures ≠ [] := by intro hn; rw [hn] at lookup; cases lookup
    have resp {E : Type} (stop : E) :
        Table.respond t.aux.procedures idx (prod a ρ') stop t =
          f.code.respond (prod a ρ') stop t := by
      rw [align.procedures existsEntry,Table.respond,dif_pos idx.isLt,atIndex]
    cases u.p <;> exact resp _
  obtain ⟨_,target,call,exec⟩ := lib lookup
  obtain ⟨locals,params,h⟩ := exec align rep
  have args : Stele.evalExprs? u.cfg (u.fr l) world [e] = .ok [x] := by
    simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind,pure]
  cases result : f.code.result (prod a ρ') with
  | inl e =>
    simp only [result] at h
    simp only [Fuel.request,req,Procedure.respond,result,Fuel.resume] at path; cases path
    exact ⟨_,.internalCallRevert args call params h,.reverted⟩
  | inr z =>
    rcases z with ⟨y,⟨⟩⟩
    simp only [result] at h
    obtain ⟨fr,e',v,body,after,rep'⟩ := h
    simp only [Fuel.request,req,Procedure.respond,result,Fuel.resume] at path
    exact ⟨_,.internalCallReturn (value := some [v]) args call params body,
      .normal (after.insert rep' dest) (local_frame l dest v)
        ((sync.shift j sel).pushVar ⟨dest,f.ret⟩ rep') tail path⟩

end Invoke
end SteleBridge.Elab
