import Backend.Evm.Lower.Block

/-! # Linking a shared callee table

After closing the local exits, the support of the main block selects the
bodies to append. Each retained entry discharges one label import and
all its call sites share that label. Skipped entries emit no code. -/

set_option autoImplicit false

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding

variable {n pc stop : Nat} {code : List Opcode} {ls ks : List Nat} {es : List Entry}

private def appendEntry (e : Entry) (f : Fragment n none ⟨[],e.height :: ks⟩) :
    Fragment n none ⟨[],ks⟩ :=
  .block f (.link (.right (Split.allRight ks).flip) (Cover.allRight ks).flip) e.body

private theorem appended {e : Entry} {f : Fragment n none ⟨[],e.height :: ks⟩}
    {i : Addresses ks} (p : Placed (appendEntry e f) code pc stop i) :
    ∃ entry a, jumpTarget code a = some entry ∧ nth? code entry = some .jumpdest ∧
      Placed f code pc entry (a,i) ∧ Placed e.body code (entry+1) stop ⟨⟩ := by
  obtain ⟨entry,a,hit,here,main,callee⟩ := p.link
  rw [Sep.splitFlip,passSplit] at main
  change Placed f code pc entry (a,(Split.allRight ks).flip.merge i ⟨⟩) at main
  rw [passMerge] at main
  exact ⟨entry,a,hit,here,main,callee⟩

private def linkEntries : (es : List Entry) → {ks : List Nat} → Thin ks (es.map Entry.height) →
    Fragment n none ⟨[],ks⟩ → Fragment n none ⟨[],[]⟩
  | [], _, .nil, f => f
  | _ :: es, _, .skip i, f => linkEntries es i f
  | e :: es, _, .keep i, f => linkEntries es i (appendEntry e f)

private theorem unused (code : List Opcode) :
    ∃ a : Nat × Nat, jumpTarget code a.1 ≠ some a.2 := by
  cases hit : jumpTarget code 0 with
  | none => exact ⟨(0,0),fun eq => nomatch hit.symm.trans eq⟩
  | some pc => exact ⟨(0,pc+1), fun eq =>
      Nat.succ_ne_self _ (Option.some.inj (eq.symm.trans hit))⟩

private theorem linked {i : Thin ks (es.map Entry.height)} {f : Fragment n none ⟨[],ks⟩}
    (p : Placed (linkEntries es i f) code pc stop ⟨⟩) :
    ∃ mid a, Placed f code pc mid (project i a) ∧ Hits code i a ∧ Supplied code es a := by
  induction es generalizing ks stop with
  | nil =>
    cases i
    exact ⟨stop,⟨⟩,p,True.intro,True.intro⟩
  | cons e es ih =>
    cases i with
    | skip i =>
      obtain ⟨mid,a,main,hits,rest⟩ := ih (i := i) (f := f) p
      obtain ⟨x,no⟩ := unused code
      exact ⟨mid,(x,a),main,hits,(fun hit => (no hit).elim),rest⟩
    | keep i =>
      obtain ⟨mid,a,joined,hits,rest⟩ := ih (i := i) (f := appendEntry e f) p
      obtain ⟨entry,addr,hit,here,main,callee⟩ := appended joined
      exact ⟨entry,((addr,entry),a),main,⟨hit,hits⟩,(fun _ => ⟨here,mid,callee⟩),rest⟩

/-- Close a main block whose remaining imports all belong to the library. -/
def Block.attach (x : Block n (ls ++ es.map Entry.height) false) (e : ls = []) :
    Fragment n none ⟨[],[]⟩ := by
  subst ls
  exact linkEntries es x.live x.stopAt

theorem Block.attached {x : Block n (ls ++ es.map Entry.height) false} {e : ls = []}
    (p : Placed (x.attach (es := es) e) code pc stop ⟨⟩) :
    ∃ mid a, Placed x.body code pc mid (project x.live a) ∧ Hits code x.live a ∧
      Supplied code es (trailing ls a) ∧ (x.falls ≠ none → firstPC a = mid) := by
  subst ls
  obtain ⟨mid,a,main,hits,lib⟩ := linked (es := es) (i := x.live) (f := x.stopAt) p
  exact ⟨mid,a,unstop main,hits,lib,fun no => (no x.closedFall).elim⟩

end Sonatina.Typed.Lower
