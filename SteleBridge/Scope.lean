import SteleBridge.Elab

/-! # Exact storage and immutable environment along block execution -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab

open EvmBridge Sonatina Frontend.Stele Frontend.Stele.Internal

structure BindingSite (Input : Type) (permission : Stele.ContractDecl → Input → Bool → Prop)
    (covers : Layout → Stele.ContractDecl → Slots → Prop) where
  layout : Layout
  c : Stele.ContractDecl
  slots : Slots
  x : Input
  p : Bool
  mode : permission c x p
  cells : covers layout c slots

noncomputable abbrev Site := BindingSite Tx
  (fun c x p => p = (c.storage.isEmpty || x.I.perm))
  (fun layout c slots => ∀ {name v}, slot slots name = .ok v → c.storage ≠ [] ∧ v.ty = .uint256 ∧
    Stele.storageTypeAt? c.storage ⟨name,[]⟩ = some (.elem (.int Reuse.uint256Int)) ∧
    ∃ key : Ethereum.UInt256, v.slot = key.toNat ∧ layout.storage ⟨name,[]⟩ = some (.leaf (Cells.loc key)))

noncomputable abbrev Site.fr (u : Site) (l : Stele.Store) : Stele.Frame :=
  {contract := u.c, locals := l}

def Site.memory (u : Site) (s : Storage) (σ : Ethereum.AccountMap) : Prop :=
  if u.c.storage.isEmpty then u.x.σ = σ else ExactStorage u.x.I.codeOwner u.x.σ s σ

def Aligned (u : Site) (l : Stele.Store) (e : EVM.State) (t : State) : Prop :=
  (∀ n er ty, l.get? n ≠ some (.storageRef er ty)) ∧
  e.executionEnv = u.x.I ∧
  t.fields = Typed.Lower.callFields (frameData u.x.I) ∧
  u.memory t.store e.accountMap

variable {u : Site} {l : Stele.Store} {e : EVM.State} {t : State}

theorem Aligned.clean (h : Aligned u l e t) : ∀ n er ty, l.get? n ≠ some (.storageRef er ty) := h.1
theorem Aligned.env (h : Aligned u l e t) : e.executionEnv = u.x.I := h.2.1
theorem Aligned.fields (h : Aligned u l e t) : t.fields = Typed.Lower.callFields (frameData u.x.I) := h.2.2.1
theorem Aligned.store (h : Aligned u l e t) : u.memory t.store e.accountMap := h.2.2.2

theorem Aligned.resolve (h : Aligned u l e t) {name v} (atSlot : slot u.slots name = .ok v) :
    Stele.resolveStorageRef? u.layout.cfg (u.fr l) e {base := name} =
      .ok (⟨name, []⟩, .elem (.int Reuse.uint256Int)) := by
  have a : Stele.evalStorageRef u.layout.cfg (u.fr l) e {base := name} = .ok ⟨name, []⟩ := by
    simp [Stele.evalStorageRef, Stele.evalStorageRefSteps, Stele.EvalResult.bind, bind, pure]
  rw [Stele.resolveStorageRef?]
  have b := (u.cells atSlot).2.2.1
  have clean := h.clean name
  cases opt : (u.fr l).locals.get? name with
  | none => rw [a]; simp only [b, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
  | some x =>
    cases x <;> first | exact (clean _ _ opt).elim | (rw [a]; simp only [b, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure])

theorem Aligned.exact (h : Aligned u l e t) (ne : u.c.storage ≠ []) :
    ExactStorage e.executionEnv.codeOwner u.x.σ t.store e.accountMap := by
  rw [h.env]
  simpa [Site.memory, ne] using h.store

noncomputable def Aligned.ctx (h : Aligned u l e t) : Context where
  p := u.p
  slots := u.slots
  st := t
  cfg := u.layout.cfg
  fr := u.fr l
  evm := e
  value := by
    rw [h.fields]
    change Represents _ (wrap256 (frameData u.x.I).callvalue) (.int e.executionEnv.weiValue.toNat)
    rw [(frameData_rel u.x.I).2.1,h.env]
    exact ⟨u.x.I.weiValue.val.isLt,rfl⟩
  sender := by
    rw [h.fields]
    change Represents _ (wrap256 (frameData u.x.I).caller) (.address e.executionEnv.source)
    rw [(frameData_rel u.x.I).1,h.env]
    have lt : u.x.I.source.val < 2^160 := u.x.I.source.isLt
    refine ⟨lt.trans (by decide),?_⟩
    rw [Decode.unpack, if_pos lt]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt lt)
  storageRead := by
    intro n v atSlot
    obtain ⟨ne,ty,_,key,off,atKey⟩ := u.cells atSlot
    refine ⟨ty,off.symm ▸ key.val.isLt,?_⟩
    have loc : Stele.solidityLeafLoc? u.layout.storage ⟨n,[]⟩ e = some (Cells.loc key) := by
      rw [Stele.solidityLeafLoc?,atKey]
    have b : u.layout.cfg.storageBackend = Stele.solidityStorageBackend u.layout.storage := rfl
    simp only [Stele.evalExpr?, h.resolve atSlot, b, Stele.solidityStorageBackend,
      Stele.solidityReadStorage?, loc, Cells.read e key (h.exact ne), off,
      Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]

theorem Aligned.insert (h : Aligned u l e t) {ty n v} (rep : Represents ty n v) (name : String) :
    Aligned u (l.insert name v) e t := by
  refine ⟨?_,h.env,h.fields,h.store⟩
  intro a er b
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  split
  · have H := rep.2
    cases ty <;> rw [Decode.unpack] at H <;> try split at H
    all_goals cases H <;> simp
  · exact h.clean a er b

theorem Aligned.write (h : Aligned u l e t) {name v} (atSlot : slot u.slots name = .ok v)
    (n : Nat) :
    u.p = e.executionEnv.perm ∧ v.ty = .uint256 ∧ ∃ e',
      Stele.assignStorageRef? u.layout.cfg (u.fr l) e .storage {base := name} (.int n) =
        .ok (u.fr l,e') ∧ Aligned u l e' (t.put v.slot n) := by
  obtain ⟨ne,ty,_,key,off,atKey⟩ := u.cells atSlot
  refine ⟨by simp [u.mode, ne, h.env],ty,
    Stele.EVM.storageStore e e.executionEnv.codeOwner key (Ethereum.UInt256.ofNat n),?_,?_⟩
  · have loc : Stele.solidityLeafLoc? u.layout.storage ⟨name,[]⟩ e = some (Cells.loc key) := by
      rw [Stele.solidityLeafLoc?,atKey]
    have b : u.layout.cfg.storageBackend = Stele.solidityStorageBackend u.layout.storage := rfl
    simp only [Stele.assignStorageRef?,h.resolve atSlot, b, Stele.solidityStorageBackend,
      Stele.solidityWriteStorage?, loc, Cells.write, Stele.EvalResult.ofOption, Stele.EvalResult.bind, bind, pure]
  · refine ⟨h.clean,?_,h.fields,?_⟩
    · unfold Stele.EVM.storageStore
      cases e.lookupAccount e.executionEnv.codeOwner <;> exact h.env
    · rw [Site.memory, if_neg (by simp [ne]), off, ← h.env]
      exact Cells.write_exact e key n (h.exact ne)

end SteleBridge.Elab
