import Backend.Reg.Machine

/-! # Executing register code

Fuel bounds the depth of the execution derivation. The returned step count
is the actual charge, including calls and every resumed continuation.
Unbound calls, unauthorized accesses, invalid operands and exhausted fuel
fail without producing a certificate. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg

private abbrev Answer (R : Nat → Result → Prop) :=
  Option ((n : Nat) × {y : Result // R n y})

variable (lib : Library) (P : Access → Prop) [DecidablePred P]

private def issue (next : ∀ b s w, Answer (Run lib P b s w))
    (i : Instr) (x : RegVal) (w : World) : Answer (Invoke lib P i x w) := by
  cases i with
  | load =>
    cases x with
    | nat k =>
      exact if h : P (.load k) then some ⟨1,_,.load h⟩ else none
    | _ => exact none
  | store =>
    cases x with
    | pair a b =>
      cases a with
      | nat k =>
        cases b with
        | nat v => exact if h : P (.store k) then some ⟨1,_,.store h⟩ else none
        | _ => exact none
      | _ => exact none
    | _ => exact none
  | abort n => exact some ⟨1,_,.abort⟩
  | call f =>
    cases h : lib f with
    | none => exact none
    | some b =>
      exact (next b (argument x) w).map fun r => ⟨1+r.1,r.2.val,.call h r.2.property⟩

private def dropExit {b s w g y} (run : Run lib P b s w g y) :
    Answer (Run lib P (.skip b) s w) := by
  cases y with
  | ret i _ _ =>
    cases i with
    | zero => exact none
    | succ _ => exact some ⟨g,_,.skip run .outer⟩
  | abort => exact some ⟨g,_,.skip run .stop⟩

private def execute : (fuel : Nat) → ∀ b s w, Answer (Run lib P b s w)
  | 0, _, _, _ => none
  | n + 1, b, s, w => by
    let next := execute n
    cases b with
    | trap => exact none
    | exit i r => exact some ⟨1,_,.exit⟩
    | assign d x k =>
      exact (next k (setReg s d (x.eval s)) w).map fun r =>
        ⟨1+r.1,r.2.val,.assign r.2.property⟩
    | branch r l k =>
      cases h : s r with
      | inl x =>
        exact (next l (setReg s r x) w).map fun y =>
          ⟨1+y.1,y.2.val,.left h y.2.property⟩
      | inr x =>
        exact (next k (setReg s r x) w).map fun y =>
          ⟨1+y.1,y.2.val,.right h y.2.property⟩
      | _ => exact none
    | unpack r k =>
      cases h : s r with
      | pair x y =>
        exact (next k (setReg (setReg s r x) (r+1) y) w).map fun z =>
          ⟨1+z.1,z.2.val,.unpack h z.2.property⟩
      | _ => exact none
    | request i x d k =>
      refine (issue lib P next i (x.eval s) w).bind ?_
      rintro ⟨g,y,h⟩
      cases y with
      | abort => exact some ⟨g,_,.stop h⟩
      | ret i a t =>
        cases i with
        | succ => exact none
        | zero =>
          let link : Link := ⟨s,d,k⟩
          exact (next link.resume (link.restore a) t).map fun z =>
            ⟨g+z.1,z.2.val,.request h z.2.property⟩
    | skip body =>
      exact (next body s w).bind fun x => dropExit lib P x.2.property
    | join body d k =>
      refine (next body s w).bind ?_
      rintro ⟨g,y,h⟩
      cases y with
      | abort => exact some ⟨1+g,_,.bypass h .stop⟩
      | ret i a t =>
        cases i with
        | succ => exact some ⟨1+g,_,.bypass h .outer⟩
        | zero =>
          exact (next k (setReg s d a) t).map fun z =>
            ⟨1+g+z.1,z.2.val,.join h z.2.property⟩
    | loop r body =>
      refine (next body s w).bind ?_
      rintro ⟨g,y,h⟩
      cases y with
      | abort => exact some ⟨1+g,_,.done h .stop⟩
      | ret i a t =>
        cases i with
        | succ => exact some ⟨1+g,_,.done h .outer⟩
        | zero =>
          exact (next (.loop r body) (setReg s r a) t).map fun z =>
            ⟨1+g+z.1,z.2.val,.again h z.2.property⟩

/-- Every successful interpretation carries its own confined execution proof. -/
def exec (cd : Regs) (code : Code) (P : Access → Prop) [DecidablePred P]
    (w : World) (fuel : Nat) :
    Option ((g : Nat) × {o : Outcome // EndsIn cd code P w g o}) := by
  refine (execute code.lib P fuel code.main (code.init cd) w).bind ?_
  rintro ⟨g,y,h⟩
  cases y with
  | abort e => exact some ⟨g,.aborted e,h⟩
  | ret i x t =>
    cases i with
    | succ => exact none
    | zero => exact some ⟨g,.returned x t,h⟩

end Sonatina.Reg
