import EvmBridge.State
import Backend.Evm.Lower
import Backend.Evm.Dialects

/-! A closed input selects one of two exits. A spill forces the guard and
return path to read back the supplied word from memory. -/

namespace EvmBridge.Checks
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower

private abbrev W : Ty Bool := .base true
private abbrev Word := WordArith.sig true
private abbrev Stop := Abort.sig Bool
private abbrev L := Sig.sum Word.Pure Word.Eff Stop.Pure Stop.Eff

private def ops : PureOp L V :=
  PureOp.sum (WordArith.nat (w := true) (V := V) rfl) (fun op => nomatch op)

private def rt : Runtime L Unit Unit where
  machine := Sig.sumMachine (fun q => nomatch q.1.op) (Abort.machine ())
  spec := Prelude.Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines _ _ _ := True
  Change _ _ a b := b.storage = a.storage ∧ b.logs = a.logs
  Reverts _ data := data = []
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := ⟨rfl,rfl⟩
  trans x y := ⟨y.1.trans x.1,y.2.trans x.2⟩

private theorem safe : SpillSafe rt 64 := ⟨fun h e _ =>
    let st := congrArg World.storage e
    let lg := congrArg World.logs e
    ⟨h,st,lg⟩⟩

private def compiler : PureCompiler (L := L) ops :=
  PureCompiler.sum (E₁ := Word.Eff) (E₂ := Stop.Eff)
    (compileWord true) (fun op => nomatch op)

private def effects : EffectCompiler (rt.protect 64) :=
  EffectCompiler.sum _ (fun op => nomatch op) (compileAbort _ (fun _ _ h => h))

private def guard : Command L [W] [W] :=
  .cut (.prim (.inl .iszero) .var) (.both .nil) (.caseSum
    (.drop (.cut .var (.left .nil) .covar)) (.left .nil) (.left .nil)
    (.drop (.perform (.inr .revert) .unit .nil .absurd)))

private def input (flag : Bool) : Input [W] where
  read _ := ((if flag then 1 else 0 : Nat), ⟨⟩)
  code := .push ⟨0, by decide⟩ (if flag then 1 else 0)
  gas := 3
  sound := by
    intro cd
    cases flag
    · exact Runs.push (s := []) (cd := cd) ⟨0, by decide⟩ 0 rfl
    · exact Runs.push (s := []) (cd := cd) ⟨0, by decide⟩ 1 rfl

private def lower (flag : Bool) :=
  compilePlaced.{0,0,0,0,0,0} (rt := rt) (ops := ops) compiler effects safe
    0 ⟨0, by decide⟩ (input flag) guard ⟨.word, ⟨⟩⟩

/-- The only difference between the programs is the input byte at offset one. -/
def code (flag : Bool) : List Opcode :=
  let p := Opcode.push ⟨0, by decide⟩
  [p (if flag then 1 else 0), p 64, .mstore, p 64, .mload, .iszero, p 21, .jumpi,
    p 64, .mload, .push0, .mstore, p 32, .push0, .ret, .jumpdest, .push0, .push0, .revert]

private theorem assembly (flag : Bool) :
    ((lower flag).map fun p => (p.fst, p.snd.gas, assemble p.snd.fragment)) =
      some (1, some 77, some (code flag)) := by
  cases flag <;> decide +kernel

theorem fixture_core (flag : Bool) : Core (code flag) := by
  intro i o h
  have mem := List.mem_of_getElem? (nth?_eq_getElem? _ _ ▸ h)
  simp only [code, List.mem_cons, List.not_mem_nil] at mem
  repeat' first | exact True.intro | contradiction | rcases mem with rfl | mem

theorem fixture_size (flag : Bool) : (encode (code flag)).length < wordMod := by
  cases flag <;> decide +kernel

theorem fixture_endsIn (flag : Bool) (cd : CallData) (st : Storage) :
    ∃ g, g ≤ 77 ∧ Machine.EndsIn cd (code flag) (fun _ => False) ⟨0,[],World.entry st⟩ g
      (if flag then .returned (beBytes 32 1) st [] else .reverted []) := by
  have compiled := assembly flag
  cases build : lower flag with
  | none => rw [build] at compiled; contradiction
  | some p =>
    rw [build, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at compiled
    obtain ⟨_, cap, asm⟩ := compiled
    have v : Command.Verify ops rt.spec false (fun _ => PUnit.{1})
        guard ((input flag).read cd) () := Command.Verify.trivial ops guard _ _
    cases flag with
    | true =>
      obtain ⟨g,dst,le,ends,_,ch⟩ := p.snd.soundFree asm cd (w := World.entry st) v ⟨trivial,trivial⟩
        (z := .inl (1 : Nat)) (sent' := ()) rfl True.intro
      rw [cap] at le
      have temp : dst.transient = fun _ => 0 := funext fun k => ends.transientFrame (fun _ h => h) k (fun h => h)
      rw [ch.1.1, ch.1.2, temp, ends.noSnapshot (fun _ h => h)] at ends
      exact ⟨g, le, ends⟩
    | false =>
      obtain ⟨path⟩ := (guard.evalFree_rel rt.machine ops ⟨trivial,trivial⟩ ((input false).read cd)
        () (.inl ())).mpr rfl
      obtain ⟨g,le,ends⟩ := p.snd.abort asm cd (w := World.entry st) v path
        (data := []) rfl True.intro
      rw [cap] at le
      exact ⟨g, le, ends⟩

end EvmBridge.Checks
