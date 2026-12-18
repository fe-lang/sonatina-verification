import SonatinaExamples.Stele.Compiler

/-! # Exit conventions for the scalar ABI dispatcher -/

set_option autoImplicit false
namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower _root_.Frontend.Stele

/-- Each ABI exit carries its own terminator. Only the ports used by a given
dispatcher survive the term's exit thinning. -/
def abiReturns : Prelude.All ReturnCode ABIExits := (.unit,.word,⟨⟩)

def encodeABI : ExitVal Lower.V ABIExits → Bytes := encodeReturns abiReturns

end SonatinaExamples.Stele
