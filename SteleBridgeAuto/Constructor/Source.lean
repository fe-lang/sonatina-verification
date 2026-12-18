import SteleBridgeAuto.Constructor.Build
import SteleBridge.Apply
import SteleBridge.Statements
import SteleBridge.Constructor

/-! # From source construction to a published runtime

The ordinary block simulation starts with decoded parameters and zero
immutables. Every normal exit publishes the synchronized values. The
only other possibilities are a clean revert and exhaustion of the
oracle's gas budget.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Frontend.Stele Frontend.Stele.Internal Frontend.Stele.Constructor
open Sonatina Sonatina.Sequent SonatinaExamples.Stele.Constructor
open Elab

variable {layout : Layout} {cfg : Stele.Config} {c : Stele.ContractDecl}
  {src : ExtendedDecl} {ps : List Param} {body : List Stmt} {code : List Opcode}
  {d : Term src ps body code} {x : Tx} {args : List Stele.Value} {bs : Bytes}

private theorem endValue {u : Site} {Γ : Internal.Ctx} {l : Data}
    {s : Locals Γ} {ρ : Env V Γ} {σ : State} {k : Nat} {vs : List Param} {out : Relational.Out State (Stop u.p) (ExitVal V [frame vs, Pair])} {z : C [frame vs, Pair] Γ}
    (sync : Sync s ρ l) (el : resume vs .here s = .ok z)
    (path : Builder.cmd (machineFor u.p) z ρ σ k = some out) :
    ∃ val, out = .inr (.inl val,σ) ∧ Packed vs l val := by
  unfold Internal.resume at el
  cases packEq : pack s vs <;> rw [packEq] at el <;> cases el
  rw [Builder.cmd_cut,Builder.cons_covar] at path
  exact ⟨_, (Option.some.inj path).symm,pack_ok sync packEq⟩

private theorem initial_ok (u : Site) (ctor : u.b.ctor = true)
    (fit : Stele.immutablesFit u.c (Stele.initialImmutables u.c))
    (clean : ∀ n er ty, (entry u.c args).locals.get? n ≠ some (.storageRef er ty)) :
    Aligned u (entry u.c args) u.x.state (initial u.x ∅) :=
  ⟨clean,rfl,rfl,rfl,inputs_entry u.x ∅,fun _ => fit,fun no => by simp [ctor] at no,rfl⟩

private theorem execution (agree : layout.Agrees cfg c)
    (ing : Ingest.extended layout c = .ok src) (adm : admitExtended src = .ok ())
    (pub : ps.all (fun p => !secret p.name))
    (parsed : Ingest.blockIn (context src) c.ctor.body = .ok body)
    (safe : Admission.statementsIn (context src) body = .ok ())
    (el : elaborate (decl src ps body) (outputs src.immutables code) = .ok d)
    (grants : Grants.safe true true d.term) (normal : normalOnly d)
    (img : Image d (Template.image code).size (offsets code))
    (allowed : x.I.perm = true) (ar : args.length = c.ctor.params.length)
    (ids : c.ctor.params.map Stele.Param.name = ps.map Param.name)
    (values : Values bs 0 ps args) (small : x.I.code.size < wordMod)
    (bytes : x.I.code = EvmBridge.image img.ops ((Template.image code).data.toList ++ bs)) :
    Ctor.Matched x cfg c args (runtimeCodeOf code) := by
  unfold Frontend.Stele.Constructor.elaborate at el
  cases v : validateParams (decl src ps body).params <;> rw [v] at el
  · cases el
  cases vi : validateParams (decl src ps body).imms <;> rw [vi] at el
  · cases el
  let u := site agree ing adm x true allowed.symm true
  let tail := (Template.image code).data.toList ++ bs
  have sync := synced (Ingest.imms_ok ing) u.nodup ids pub v ar values
  have alg := initial_ok (args := args) u rfl sync.2.1 sync.2.2
  obtain ⟨checked⟩ := Grants.verify d.term (env d bs) (initial x ∅)
    ⟨rfl,rfl,rfl,rfl⟩ grants
  have sim := simulation (runtime := Template.image code) img (cd := Ctor.cd x tail) (w := Ctor.world x)
    rfl ⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩ rfl checked
  by_cases finite : ∃ out, Nonempty (d.term.eval (ElgotModel.rel machine ops) (env d bs) (initial x ∅) out)
  · obtain ⟨out,⟨path⟩⟩ := finite
    obtain ⟨k,path'⟩ := (d.term.relIffFuel machine ops _ _ _).mp ⟨path⟩
    have sound : ExprSound u := by
      intro _ ok _ _ _ h _
      exact exprSourceSim h.ctx ok
    have corr : Correct u (stmts u.slots body) (Elab.Seq u c.ctor.body) := statements_ok (u := u) sound c.ctor.body parsed safe
    have names' := names (decl src ps body).inputs
    obtain ⟨r,exec,post⟩ := corr alg True.intro sync.1 names' none (D := [frame (outputs src.immutables code), Pair])
      (.there .here) (Internal.resume (outputs src.immutables code) .here) (d := d) el (fuel := k) (out := out) path'
    have ctor : ∀ {r}, Stele.ExecFuncBody cfg (u.fr (entry c args)) x.state c.ctor.body r →
        Stele.steleCtorExec cfg c args x.σ x.σ₀ x.gas x.A x.I r :=
      fun h => .intro (evmState := x.state) (argsStore := (entry c args).locals) rfl ar rfl h
    change Obs u [frame (outputs src.immutables code),Pair] at out
    cases post with
    | normal align _ sync' _ compiled run =>
      obtain ⟨val,rfl,packed⟩ := endValue (u := u) sync' compiled run
      obtain ⟨ws,loc,payload,eq⟩ := publishes (imms := src.immutables) (code := code) packed
      obtain ⟨present,_,_,done⟩ := sim.2.2 path ws loc payload
      rw [eq] at done
      have store := align.store
      unfold Site.memory at store
      rw [present] at store
      exact Ctor.success allowed bytes small (ctor (.execBlockOK exec)) (align.immutable rfl) store done
    | reverted =>
      obtain ⟨_,done⟩ := sim.2.1 path
      exact Ctor.failure allowed bytes small (ctor (.execBlockRevert exec)) done
    | returned _ _ => exact False.elim (normalOnly_ok normal path)
    | forbidden bad => cases bad
  · have timeout (n) : d.term.eval (ElgotModel.fuel machine ops) (env d bs) (initial x ∅) n = none := by
      cases h : d.term.eval (ElgotModel.fuel machine ops) (env d bs) (initial x ∅) n with
      | none => rfl
      | some out => exact (finite ⟨out,(d.term.relIffFuel machine ops _ _ _).mpr ⟨n,h⟩⟩).elim
    obtain ⟨_,_,low,go⟩ := sim.1 timeout (22100 * x.gas.toNat + 1)
    exact Ctor.oog allowed bytes small go low

theorem constructor (agree : layout.Agrees cfg c)
    (dep : cfg.selfDeployment = Stele.genSolidityConstructorDeployment c.ctor.params)
    (ing : Ingest.extended layout c = .ok src) (adm : admitExtended src = .ok ())
    (params : c.ctor.params.mapM readParam = .ok ps) (pub : ps.all (fun p => !secret p.name))
    (parsed : Ingest.blockIn (context src) c.ctor.body = .ok body)
    (safe : Admission.statementsIn (context src) body = .ok ())
    (el : elaborate (decl src ps body) (outputs src.immutables code) = .ok d)
    (grants : Grants.safe true true d.term) (normal : normalOnly d)
    (img : Image d (Template.image code).size (offsets code)) :
    Stele.typedConstructorRefinement cfg
      (output (src := src) (ps := ps) (body := body) (code := code) img).initcode c (runtimeCodeOf code) := by
  intro σ σ₀ g A I args deployment encoded actual empty perm
  rw [dep] at encoded
  obtain ⟨b,rfl,size,ids,ar,v⟩ := args_ok params encoded
  let x : Tx := ⟨σ,σ₀,g,A,I⟩
  apply execution (x := x) agree ing adm pub parsed safe el grants normal img perm ar ids v
  · change I.code.size < wordMod
    rw [actual,ByteArray.size_append,size]
    have fit := img.fits
    have head := img.size
    change (⟨(encode img.ops ++ encode code).toArray⟩ : ByteArray).size + 32*ps.length < wordMod
    simp only [ByteArray.size,List.size_toArray,List.length_append]
    have n : (Template.image code).size = (encode code).length := List.size_toArray
    change img.head + (Template.image code).size + 32 * ps.length ≤ 49152 at fit
    exact lt_of_le_of_lt (by omega) (by decide : 49152 < wordMod)
  · change I.code = _
    rw [actual]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [EvmBridge.image_data]
    simp [Output.initcode,output,Template.image,EvmBridge.codeBytes]

end SteleBridge.Creation
