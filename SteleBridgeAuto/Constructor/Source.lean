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
namespace SteleBridge.Creation
open Frontend.Stele Frontend.Stele.Internal Frontend.Stele.Constructor
open Sonatina Sonatina.Sequent SonatinaExamples.Stele.Constructor
open Elab

variable {layout : Layout} {cfg : Stele.Config} {c : Stele.ContractDecl}
  {args : List Stele.Value} {p : PreparedCtor}

private theorem initial_ok (u : Site) (ctor : u.b.ctor = true)
    (fit : Stele.immutablesFit u.c (Stele.initialImmutables u.c))
    (clean : ∀ n er ty, (entry u.c args).locals.get? n ≠ some (.storageRef er ty)) :
    Aligned u (entry u.c args) u.x.state (initial u.x ∅) :=
  ⟨clean,rfl,rfl,rfl,by
     unfold Site.memory
     rw [show (initial u.x ∅).aux.token = EvmBridge.encodeToken u.x.σ from rfl, EvmBridge.decode_encodeToken]
     exact inputs_entry u.x ∅,
   fun _ => fit,fun no => by simp [ctor] at no,
   ⟨rfl,rfl,by rw [show (initial u.x ∅).aux.token = EvmBridge.encodeToken u.x.σ from rfl,
      EvmBridge.decode_encodeToken]; rfl⟩⟩

/-- A creation transaction supplies one canonical ABI suffix after the
linked runtime, within the oracle's code-size domain. -/
def DeployCall (p : PreparedCtor) (c : Stele.ContractDecl) (x : Tx) (args : List Stele.Value) : Prop :=
  ∃ bs, x.I.perm = true ∧ args.length = c.ctor.params.length ∧
    c.ctor.params.map Stele.Param.name = p.params.map Param.name ∧
    Values bs 0 p.params args ∧ x.I.code.size < wordMod ∧
    x.I.code = EvmBridge.image p.image.ops ((Template.image p.code).data.toList ++ bs)

private theorem execution {x : Tx} (agree : layout.Agrees cfg c)
    (valid : p.Valid layout c) (call : DeployCall p c x args) :
    Ctor.Matched x cfg c args (runtimeCodeOf p.code) := by
  rcases p with ⟨src,ps,body,code,d,img⟩
  obtain ⟨ing,adm,_,pub,parsed,safe,el,grants⟩ := valid
  dsimp only at ing adm pub parsed safe el grants
  simp only [DeployCall] at call
  obtain ⟨bs,allowed,ar,ids,values,small,bytes⟩ := call
  unfold Frontend.Stele.Constructor.elaborate at el
  cases v : validateParams (decl src ps body).params <;> rw [v] at el
  · cases el
  cases vi : validateParams (decl src ps body).imms <;> rw [vi] at el
  · cases el
  let u := site agree ing adm x true allowed.symm true
  let tail := (Template.image code).data.toList ++ bs
  have sync := synced (Ingest.imms_ok ing) u.nodup ids pub v ar values
  have alg := initial_ok (args := args) u rfl sync.2.1 sync.2.2
  obtain ⟨checked⟩ := Grants.verify d.thinD d.term (env d bs) (initial x ∅)
    ⟨rfl,rfl,rfl,rfl⟩ grants
  have sim := simulation (runtime := Template.image code) img (cd := Ctor.cd x tail) (w := Ctor.world x)
    rfl ⟨rfl,rfl,rfl,rfl,fun _ => ⟨fun _ => rfl,rfl,rfl⟩⟩ ⟨rfl,rfl,rfl⟩ rfl checked
  by_cases finite : ∃ out, Nonempty (d.term.evalIn (ElgotModel.rel machine ops) d.thinD (env d bs) (initial x ∅) out)
  · obtain ⟨out,⟨path⟩⟩ := finite
    obtain ⟨k,path'⟩ := (d.term.relIffFuelIn machine ops d.thinD _ _ _).mp ⟨path⟩
    have sound : ExprSound u := by
      intro _ ok _ _ _ h _
      exact exprSourceSim h.ctx ok
    have corr : Correct u (stmts u.slots body) (Elab.Seq u c.ctor.body) := statements_ok (u := u) sound c.ctor.body parsed safe
    have names' := names (decl src ps body).inputs
    obtain ⟨r,exec,post⟩ := corr alg True.intro sync.1 names' (.publish (outputs src.immutables code))
      (D := [frame (outputs src.immutables code), Pair]) .here .outside (Internal.resume (outputs src.immutables code) .here) (d := d) el (fuel := k) (out := out) path'
    have ctor : ∀ {r}, Stele.ExecFuncBody cfg (u.fr (entry c args)) x.state c.ctor.body r →
        Stele.steleCtorExec cfg c args x.σ x.σ₀ x.gas x.A x.I r :=
      fun h => .intro (evmState := x.state) (argsStore := (entry c args).locals) rfl ar rfl h
    have publish {l e t v y} (align : Aligned u l e t)
        (term : v = none ∨ v = some [])
        (result : Stele.ExecFuncBody cfg (u.fr (entry c args)) x.state c.ctor.body
          (.returned (u.fr l) e v))
        (packed : Packed (outputs src.immutables code) l y)
        (finished : d.term.evalIn (ElgotModel.rel machine ops) d.thinD (env d bs) (initial x ∅)
          (.inr (.inl y,t))) : Ctor.Matched x cfg c args (runtimeCodeOf code) := by
      obtain ⟨ws,loc,payload,eq⟩ := publishes (imms := src.immutables) (code := code) packed
      obtain ⟨present,token,_,_,done⟩ := sim.2.2 finished ws loc payload
      rw [eq] at done
      have store := align.store
      unfold Site.memory at store
      rw [present,token,show (initial x ∅).aux.token = EvmBridge.encodeToken x.σ from rfl,
        EvmBridge.decode_encodeToken] at store
      exact Ctor.success allowed bytes small ⟨_,term,ctor result⟩ (align.immutable rfl) store done
    change Obs u [frame (outputs src.immutables code),Pair] at out
    cases post with
    | normal align _ sync' _ compiled run =>
      unfold Internal.resume at compiled
      rename_i s _ _ _ _
      cases packEq : pack s (outputs src.immutables code) <;> rw [packEq] at compiled <;> cases compiled
      rw [Builder.cmd_cut,Builder.cons_covar] at run
      cases Option.some.inj run
      exact publish align (.inl rfl) (.execBlockOK exec) (pack_ok sync' packEq) path
    | returned align delivered =>
      unfold Delivered at delivered
      obtain ⟨rfl,packed⟩ := delivered
      exact publish align (.inr rfl) (.execBlockRet exec) packed path
    | reverted =>
      obtain ⟨_,done⟩ := sim.2.1 path
      exact Ctor.failure allowed bytes small (ctor (.execBlockRevert exec)) done
    | forbidden bad => cases bad
  · have timeout (n) : d.term.evalIn (ElgotModel.fuel machine ops) d.thinD (env d bs) (initial x ∅) n = none := by
      cases h : d.term.evalIn (ElgotModel.fuel machine ops) d.thinD (env d bs) (initial x ∅) n with
      | none => rfl
      | some out => exact (finite ⟨out,(d.term.relIffFuelIn machine ops d.thinD _ _ _).mpr ⟨n,h⟩⟩).elim
    obtain ⟨_,_,low,go⟩ := sim.1 timeout (22100 * x.gas.toNat + 1)
    exact Ctor.oog allowed bytes small go low

theorem constructor (agree : layout.Agrees cfg c)
    (dep : cfg.selfDeployment = Stele.genSolidityConstructorDeployment c.ctor.params)
    (valid : p.Valid layout c) :
    Stele.typedConstructorRefinement cfg p.output.initcode c (runtimeCodeOf p.code) := by
  intro σ σ₀ g A I args deployment encoded actual empty perm
  rw [dep] at encoded
  obtain ⟨b,rfl,size,ids,ar,v⟩ := args_ok valid.params encoded
  let x : Tx := ⟨σ,σ₀,g,A,I⟩
  refine execution (x := x) agree valid ⟨b.data.toList,perm,ar,ids,v,?_,?_⟩
  · change I.code.size < wordMod
    rw [actual,ByteArray.size_append,size]
    have fit := p.image.fits
    have head := p.image.size
    change (⟨(encode p.image.ops ++ encode p.code).toArray⟩ : ByteArray).size + 32*p.params.length < wordMod
    simp only [ByteArray.size,List.size_toArray,List.length_append]
    have n : (Template.image p.code).size = (encode p.code).length := List.size_toArray
    change p.image.head + (Template.image p.code).size + 32 * p.params.length ≤ 49152 at fit
    exact lt_of_le_of_lt (by omega) (by decide : 49152 < wordMod)
  · change I.code = _
    rw [actual]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [EvmBridge.image_data]
    simp [Output.initcode,PreparedCtor.output,Template.image,EvmBridge.codeBytes]

end SteleBridge.Creation
