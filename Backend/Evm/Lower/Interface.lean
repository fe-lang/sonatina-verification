import Backend.Evm.Lower.Layout

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

/-- One EVM frame starts at PC zero with no operand stack. Normal outcomes
expose storage and logs, while the machine tracks memory during execution. -/
abbrev evmMachine : Backend.TargetMachine where
  Code := List Opcode
  Env := CallData
  World := World
  Access := Access
  Ret := Bytes
  Abort := Bytes
  Outcome := Outcome
  returned data w := .returned data w.storage w.logs w.transient w.snapshot
  aborted := .reverted
  EndsIn cd code allowed w := Machine.EndsIn cd code allowed ⟨0, [], w⟩
  endsIn_mono incl run := run.mono incl
  Preserved P w w' :=
    (Access.NoExternal P → ∀ k, ¬ P (.sstore k) → w'.storage k = w.storage k) ∧ (¬ P .log → w'.logs = w.logs)
  endsIn_frame run := run.frame

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Γ₁ Θ Δ : Ctx L.Base}

abbrev Runtime (L : Sig) (R : Type r) (E : Type err) :=
  Backend.Runtime evmMachine L V R E

variable {R : Type r} {E : Type err} {rt : Runtime L R E}

abbrev Framing (rt : Runtime L R E) [PRSA R] (Bad : E → Type b) :=
  Backend.Framing rt Bad

structure PureCode (ops : PureOp L V) (op : L.Pure A B) (h : Nat) where
  code : Closed (h + width A) (h + width B)
  gas : Nat
  sound : ∀ (cd : CallData) (x : Val V A) (s : List Nat), s.length = h →
    Runs code cd (enc A x ++ s) (enc B (ops op x) ++ s) gas

abbrev PureCompiler (ops : PureOp L V) :=
  {A B : Ty L.Base} → (op : L.Pure A B) → (h : Nat) → Option (PureCode ops op h)

/-- A request can use both the environment and its particular source admission. -/
def Returns (rt : Runtime L R E) (op : L.Eff A B) (h : Nat)
    (code : Closed (h + width A) (h + width B)) (gas : Option Nat) : Prop :=
  ∀ (cd : CallData) (x : Val V A) {sent y sent' w},
    rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = .inr (y,sent') → rt.Refines sent cd w →
    ∃ w', rt.Refines sent' cd w' ∧ rt.Change sent sent' w w' ∧
      ∀ (s : List Nat), s.length = h →
        RunsWith code cd (rt.Allowed sent) (enc A x ++ s) w (enc B y ++ s) w' gas

/-- A returning fragment may revert before its fall-through point. When
the provider reports a clean stop the same code must produce its payload. -/
def Stops (rt : Runtime L R E) (op : L.Eff A B) (h : Nat)
    (code : Closed (h + width A) (h + width B)) (gas : Option Nat) : Prop :=
  ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
    rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
    ∀ s : List Nat, s.length = h → ∀ {prog pc stop}, Placed code prog pc stop ⟨⟩ →
      ∃ g, Within gas g ∧ Machine.EndsIn cd prog (rt.Allowed sent)
        ⟨pc, enc A x ++ s, w⟩ g (.reverted data)

inductive Reply (rt : Runtime L R E) (h : Nat) :
    {A B : Ty L.Base} → L.Eff A B → Type (max u e) where
  | fallible {A B} {op : L.Eff A B}
      (code : Closed (h + width A) (h + width B)) (gas : Option Nat)
      (sound : Returns rt op h code gas)
      (stop : Stops rt op h code gas) :
      Reply rt h op
  | abort {A} {op : L.Eff A .zero} (body : Fragment (h + width A) none ⟨[],[]⟩)
      (gas : Option Nat)
      (sound : ∀ cd x {sent e data w}, rt.spec.Pre (⟨op,x⟩,sent) →
        rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → rt.Refines sent cd w →
        ∀ (s : List Nat), s.length = h → ∀ {code pc stop}, Placed body code pc stop ⟨⟩ →
          ∃ g, Within gas g ∧ Machine.EndsIn cd code (rt.Allowed sent)
            ⟨pc, enc A x ++ s, w⟩ g (.reverted data)) :
      Reply rt h op

/-- Primitives that cannot revert discharge the stop obligation vacuously. -/
def Reply.returning {h : Nat} {op : L.Eff A B}
    (code : Closed (h + width A) (h + width B)) (gas : Option Nat)
    (sound : Returns rt op h code gas)
    (never : ∀ x sent e data, rt.machine (⟨op,x⟩,sent) = .inl e → rt.Reverts e data → False) :
    Reply rt h op :=
  .fallible code gas sound fun _ x _ _ _ _ _ step clean => (never x _ _ _ step clean).elim

def Reply.emptyRevert {h : Nat} {op : L.Eff A .zero}
    (empty : ∀ e data, rt.Reverts e data → data = []) : Reply rt h op :=
  .abort revertCode (some 4) (by
    intro cd x sent e data w _ _ clean _ _ hs code pc stop p
    cases empty _ _ clean
    exact ⟨4,Nat.le_refl _,runRevert p (pushed (encLength _ x) hs) cd _⟩)

structure EffectCode (rt : Runtime L R E) (op : L.Eff A B) (h : Nat) where
  reply : Reply rt h op

abbrev EffectCompiler (rt : Runtime L R E) :=
  {A B : Ty L.Base} → (op : L.Eff A B) → (h : Nat) → Option (EffectCode rt op h)

structure Input {S : Type u} (Γ : Ctx S) where
  read : CallData → Env V Γ
  code : Closed 0 (ctxWidth Γ)
  gas : Nat
  sound : ∀ cd, Runs code cd [] (stack (read cd)) gas

/-- Closed commands need no loader. -/
def Input.empty {S : Type u} : Input ([] : Ctx S) :=
  ⟨fun _ => ⟨⟩, .skip, 0, by
    intro _ _ _ _ _ p
    cases p.skip
    exact .refl _⟩

def Input.wordsCtx {S : Type u} (a : S) : Nat → Ctx S
  | 0 => []
  | n+1 => (.base a) :: wordsCtx a n

/-- Read consecutive ABI words, with each byte offset encoded by PUSH2. -/
def Input.words {S : Type u} (a : S) (n : Nat) (offset : Nat := 0) : Input (wordsCtx a n) :=
  match n with
  | 0 => .empty
  | m + 1 =>
    let tail := words a m (offset + 32)
    let pushWidth : Fin 32 := ⟨1, by decide⟩
    { read := fun cd => (wrap256 (cd.word (offset % 256 ^ (pushWidth.val + 1))), tail.read cd)
      code := .before tail.code (.before (.push pushWidth offset) .calldataload)
      gas := tail.gas + (3 + 3)
      sound := by
        intro cd _ _ _ w p
        exact Runs.then (tail.sound cd)
          (Runs.then (Runs.push pushWidth offset (stack_length (tail.read cd)))
            (Runs.calldataload (stack_length (tail.read cd)))) w p }

/-- The external continuation chooses an ABI independently of internal jumps. -/
structure ReturnCode {S : Type u} (A : Ty S) where
  encode : Val V A → Bytes
  code : Fragment (width A) none ⟨[],[]⟩
  gas : Nat
  sound : ∀ {prog pc stop}, Placed code prog pc stop ⟨⟩ →
    ∀ cd w x, ∃ g, g ≤ gas ∧ Machine.EndsIn cd prog (fun _ => False)
      ⟨pc,enc A x,w⟩ g (.returned (encode x) w.storage w.logs w.transient w.snapshot)

def ReturnCode.word {S : Type u} {a : S} : ReturnCode (.base a) :=
  ⟨beBytes 32,returnWord,13,fun p cd w x => runReturn p cd w x⟩

def ReturnCode.unit {S : Type u} : ReturnCode (.one : Ty S) :=
  ⟨fun _ => [],.stop,0,fun p cd w _ => ⟨0, Nat.le_refl _, runStop p cd w⟩⟩

/-- Dispatch to the statically selected ABI of the source exit. -/
def encodeReturns {S : Type u} : {Δ : Ctx S} → All ReturnCode Δ → ExitVal V Δ → Bytes
  | [], _ => PEmpty.elim
  | _ :: Δ, rc => Sum.elim rc.1.encode (encodeReturns (Δ := Δ) rc.2)

end Sonatina.Typed.Lower

namespace Sonatina.Typed.Lower
open Sonatina.Sequent
variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {rt : Runtime L R E}

/-- The observable state outside the byte memory and its high-water mark.
A spill preserves every field here, including account and host overrides. -/
def nonMemory (w : World) : World := { w with memory := fun _ => 0, activeWords := 0 }

/-- Spill code may change memory above the scratch area and the high-water mark.
Effects must separately preserve this memory through Runtime.protect. -/
structure SpillSafe (rt : Runtime L R E) (base : Nat) : Prop where
  preserve : ∀ {s cd} {w w' : World}, rt.Refines s cd w → nonMemory w' = nonMemory w → (∀ a, a < base → w'.memory a = w.memory a) →
    rt.Refines s cd w' ∧ rt.Change s s w w'

/-- Restrict the world transition for the duration of a primitive. -/
def Runtime.protect (rt : Runtime L R E) (base : Nat) : Runtime L R E :=
  { rt with
    Change := fun s t a b => rt.Change s t a b ∧ ∀ j, base ≤ j → b.memory j = a.memory j
    allowedMono := fun h => rt.allowedMono h.1
    refl := ⟨rt.refl,fun _ _ => rfl⟩
    trans := fun h k => ⟨rt.trans h.1 k.1,fun j hj => (k.2 j hj).trans (h.2 j hj)⟩ }

/-- A stricter memory footprint retains the caller's resource frame. -/
def Framing.protect [Prelude.PRSA R] {Bad : E → Type b} (f : Framing rt Bad)
    (base : Nat) : Framing (rt.protect base) Bad where
  locality := f.locality
  revertsSafe := f.revertsSafe
  restrict := @fun _ _ _ cd _ => f.restrict (cd := cd)
  rejoin := @fun _ _ _ _ _ cd _ _ σ σ' whole fresh ch =>
    f.rejoin (cd := cd) σ σ' whole fresh ch.1

def Reply.unprotect {h base : Nat} :
    {A B : Ty L.Base} → {op : L.Eff A B} → Reply (rt.protect base) h op → Reply rt h op
  | _, _, _, .abort f g ok => .abort f g ok
  | _, _, _, .fallible f g ok stop => .fallible f g (by
      intro cd x s y t w pre run ref
      obtain ⟨dst,valid,ch,path⟩ := ok cd x pre run ref
      exact ⟨dst,valid,ch.1,path⟩) stop

def EffectCompiler.unprotect {base : Nat} (effects : EffectCompiler (rt.protect base)) :
    EffectCompiler rt := fun op h => (effects op h).map fun p => ⟨p.reply.unprotect⟩

end Sonatina.Typed.Lower
