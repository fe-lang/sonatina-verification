import Backend.Evm.Lower.Interface

/-! # Physical exits

A descriptor specifies the destination and the absolute height of the
suffix it retains. Local labels precede shared procedure entries in one port context. The support
of the actual jumps is a thinning of those ports: a return, an abort and
a transfer by adjacency need no import. -/

set_option autoImplicit false
universe u
namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

inductive ExitDesc {S : Type u} (A : Ty S) where
  | label (targetH : Nat)
  | terminal (rc : ReturnCode A)

variable {S : Type u} {A : Ty S} {Δ : Ctx S} {h l : Nat}

def ExitDesc.targetH : ExitDesc A → Nat
  | .label n => n
  | .terminal _ => 0

/-- A relative entry is identified by occurrence, even for two bodies of
equal arity. The fragment itself fixes the stack budget of every site. -/
structure Entry where
  height : Nat
  body : Fragment height none ⟨[],[]⟩

structure Exits (h : Nat) (Δ : Ctx S) where
  descs : All ExitDesc Δ
  bound : AllHolds (F := ExitDesc) (fun _ x => x.targetH ≤ h) descs
  library : List Entry := []

def Exits.empty : Exits 0 ([] : Ctx S) := ⟨⟨⟩,True.intro,[]⟩

private def Exits.returns : {Δ : Ctx S} → All ReturnCode Δ → (h : Nat := 0) → Exits h Δ
  | [], _, _ => ⟨⟨⟩,True.intro,[]⟩
  | _ :: _, r, h => ⟨(.terminal r.1,(returns r.2 h).descs), ⟨Nat.zero_le _, (returns r.2 h).bound⟩,[]⟩

def Exits.terminal (rc : All ReturnCode Δ) (h : Nat := 0) (lib : List Entry := []) : Exits h Δ :=
  { returns rc h with library := lib }

def Exits.lift (ex : Exits h Δ) (l : Nat) : Exits (h+l) Δ :=
  ⟨ex.descs, AllHolds.imp _ _ (fun _ _ e => Nat.le_trans e (Nat.le_add_right _ _)) ex.bound,ex.library⟩

def Exits.push (Γ : Ctx S) (ex : Exits h Δ) : Exits (height h Γ) (A :: Δ) :=
  ⟨(.label (height h Γ),ex.descs), ⟨Nat.le_refl _, AllHolds.imp _ _
    (fun _ _ e => Nat.le_trans e ((heightWidth h Γ).symm ▸ Nat.le_add_right _ _)) ex.bound⟩,ex.library⟩

def ExitDesc.ports : {Δ : Ctx S} → All ExitDesc Δ → List Nat
  | [], _ => []
  | A :: _, (.label j, xs) => (j + width A) :: ports xs
  | _ :: _, (.terminal _, xs) => ports xs

def Exits.ports (ex : Exits h Δ) := ExitDesc.ports ex.descs ++ ex.library.map Entry.height

theorem Exits.terminalLabels (rc : All ReturnCode Δ) (h : Nat := 0) :
    ExitDesc.ports (terminal rc h).descs = [] := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => exact ih rc.2

abbrev Labels := All (fun _ : Nat => Nat × Nat)

/-- Each usable procedure label designates the promised body in the
same enclosing code. Unused library entries need no physical address. -/
def Supplied (code : List Opcode) : (es : List Entry) → Labels (es.map Entry.height) → Prop
  | [], _ => True
  | e :: es, a =>
    (jumpTarget code a.1.1 = some a.1.2 →
      nth? code a.1.2 = some .jumpdest ∧ ∃ stop, Placed e.body code (a.1.2+1) stop ⟨⟩) ∧
      Supplied code es a.2

def trailing {bs : List Nat} : (ps : List Nat) → Labels (ps ++ bs) → Labels bs
  | [], a => a
  | _ :: ps, a => trailing ps a.2

def Exits.supplied (ex : Exits h Δ) (code : List Opcode) (a : Labels ex.ports) :=
  Supplied code ex.library (trailing (ExitDesc.ports ex.descs) a)

variable {ps ls rs : List Nat}

def firstPC : {ps : List Nat} → Labels ps → Nat
  | [], _ => 0
  | _ :: _, a => a.1.2

def pushTarget (a : Nat × Nat) (t : Labels ps) : Labels (h :: ps) := (a,t)

def addresses : {ps : List Nat} → Labels ps → Addresses ps
  | [], _ => ⟨⟩
  | _ :: _, t => (t.1.1, addresses t.2)

def project (i : Thin ls ps) (t : Labels ps) : Addresses ls := i.select (addresses t)

def Hits (code : List Opcode) : {ls ps : List Nat} → Thin ls ps → Labels ps → Prop
  | _, _, .nil, _ => True
  | _, _, .keep i, t => jumpTarget code t.1.1 = some t.1.2 ∧ Hits code i t.2
  | _, _, .skip i, t => Hits code i t.2

theorem splitHits {code : List Opcode} : {ls rs ps : List Nat} →
    {i : Thin ls ps} → {j : Thin rs ps} → {t : Labels ps} →
    Hits code (i.coprod j).2.1 t → Hits code i t ∧ Hits code j t
  | _, _, _, .nil, .nil, _, _ => ⟨True.intro, True.intro⟩
  | _, _, _, .keep i, .keep j, t, h =>
    let r := splitHits (i := i) (j := j) (t := t.2) h.2
    ⟨⟨h.1,r.1⟩,h.1,r.2⟩
  | _, _, _, .keep i, .skip j, t, h =>
    let r := splitHits (i := i) (j := j) (t := t.2) h.2
    ⟨⟨h.1,r.1⟩,r.2⟩
  | _, _, _, .skip i, .keep j, t, h =>
    let r := splitHits (i := i) (j := j) (t := t.2) h.2
    ⟨r.1,h.1,r.2⟩
  | _, _, _, .skip i, .skip j, t, h => splitHits (i := i) (j := j) (t := t.2) h

def noPorts : (ps : List Nat) → Thin [] ps
  | [] => .nil
  | _ :: ps => .skip (noPorts ps)

end Sonatina.Typed.Lower
