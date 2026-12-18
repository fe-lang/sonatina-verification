import Backend.Evm.Lower.Routine

/-! # Linking verified sequent bodies

An entry has one shared label. Every invocation imports that label and binds a
fresh local return label. A callee sees the caller's return PC below the
argument and an opaque suffix below the PC. -/

set_option autoImplicit false
universe u p e i r err

namespace Sonatina.Typed.Lower.Calls
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {R : Type r} {E : Type err} {Id : Type i}
  {ops : PureOp L V} {a : L.Base}

def program [DecidableEq Id] (rt : Runtime L R E) (T : CallTable (L := L) (types Id a) (@ops) rt.spec) (run : T.Provider rt.machine)
    (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (f : Id) :
    Checked (StateProgram.{u,0,i,r,err,0} (runtime rt T run) (pureOps (types Id a))
      (Input.words a 1) (twice a f)) := do
  let base ← compile rt T run compiler effects w f
  let ops : PureOp (CallOp.sig (types Id a)) V := pureOps _
  let plain : PureCompiler (L := CallOp.sig (types Id a)) (@ops) := fun op => nomatch op
  let lib : Library (runtime rt T run) (fun _ => False) := ⟨[base.entry],by
    intro A B op
    cases op with
    | call id =>
      refine if same : id = f then ?_ else ?_
      · subst id; exact some ⟨base,.here⟩
      · exact none⟩
  compileToExcept plain (fun _ _ => none) w (Input.words a 1) (twice a f) (.word,⟨⟩) lib

end Sonatina.Typed.Lower.Calls
