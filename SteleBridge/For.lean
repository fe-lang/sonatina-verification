import SteleBridge.While

/-! # For loops

The initialization block runs once outside the loop. Each iteration has
one post block reached both by falling through and by continuing. A break
or a return bypasses that join. The common loop proof handles the fuel.
-/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd cons)

variable {u : Site} {x : Stele.Expr} {f : Eval} {ys zs : List Stele.Stmt}
  {body post : Block}

private def Onward (u : Site) (ys : List Stele.Stmt) (fr : Stele.Frame) (e : EVM.State)
    (fr' : Stele.Frame) (e' : EVM.State) : Prop :=
  Seq u ys fr e (.ok fr' e') ∨ Seq u ys fr e (.continue fr' e')

private inductive Round (u : Site) (ys zs : List Stele.Stmt)
    (fr : Stele.Frame) (e : EVM.State) : Stele.ExecResult → Prop where
  | step {fr' e' fr'' e''} : Onward u ys fr e fr' e' →
      Seq u zs fr' e' (.ok fr'' e'') → Round u ys zs fr e (.ok fr'' e'')
  | postRevert {fr' e'} : Onward u ys fr e fr' e' →
      Seq u zs fr' e' .reverted → Round u ys zs fr e .reverted
  | postStatic {fr' e'} : Onward u ys fr e fr' e' →
      Seq u zs fr' e' .staticViolation → Round u ys zs fr e .staticViolation
  | ret {fr' e' vs} : Seq u ys fr e (.returned fr' e' vs) → Round u ys zs fr e (.returned fr' e' vs)
  | leave {fr' e'} : Seq u ys fr e (.break fr' e') → Round u ys zs fr e (.break fr' e')
  | rev : Seq u ys fr e .reverted → Round u ys zs fr e .reverted
  | deny : Seq u ys fr e .staticViolation → Round u ys zs fr e .staticViolation

private theorem forRules : LoopRules u x (Round u ys zs)
    (fun fr e => Stele.ExecForLoop u.cfg fr e x zs ys) where
  stop := .falseDone
  fail := .condRevert
  step := by
    rintro _ _ _ _ _ h ⟨a,p⟩ next
    exact a.elim (fun ex => .iterate h ex p next) (fun ex => .continueIter h ex p next)
  next := by rintro _ _ _ _ _ _ ex; cases ex
  leave := by intro _ _ _ _ h p; cases p with | leave ex => exact .bodyBreak h ex
  ret := by intro _ _ _ _ _ h p; cases p with | ret ex => exact .bodyReturn h ex
  rev := by
    intro _ _ h ex
    cases ex with
    | rev a => exact .bodyRevert h a
    | postRevert a p =>
      exact a.elim (fun ex => .iteratePostRevert h ex p) (fun ex => .continuePostRevert h ex p)
  deny := by
    intro _ _ h ex
    cases ex with
    | deny a => exact .bodyStatic h a
    | postStatic a p =>
      exact a.elim (fun ex => .iteratePostStatic h ex p) (fun ex => .continuePostStatic h ex p)

private theorem withPost_ok (first : Correct u body (Seq u ys)) (last : Correct u post (Seq u zs)) :
    Correct u (withPost body post) (Round u ys zs) := by
  intro l e t align _ Γ D s ρ sync names ty i ctrl k d fuel out hc run
  cases ctrl with
  | outside => cases hc
  | inside b c =>
    let vs := locals body.writes s
    let tail : Tail D := fun s' => post.run s' (.result (.post c.vars) c.label) .outside k
    let control : Control (frame vs :: D) := .inside ⟨b.vars,.there b.label⟩ ⟨vs,.here⟩
    change (do
      let next ← unpack tail vs s
      let a ← body.run s (.result ty (.there i)) control (Internal.resume vs .here)
      return Sonatina.Frontend.join a next) = Except.ok d at hc
    cases hu : unpack tail vs s <;> rw [hu] at hc
    · cases hc
    cases ha : body.run s (.result ty (.there i)) control (Internal.resume vs .here) <;>
      rw [ha] at hc <;> cases hc
    rename_i next a
    rw [Builder.cmd_join] at run
    simp only [Fuel.bind] at run
    cases arm : cmd (machineFor u.p) a ρ t fuel <;> rw [arm] at run
    · cases run
    have advance {l' e' t' v} (ex : Onward u ys (u.fr l) e (u.fr l') e') (al : Aligned u l' e' t')
        (rest : Rest body.writes l l') (pk : Packed vs l' v)
        (go : (cons (machineFor u.p) next ρ v).run t' fuel = some out) :
        ∃ r, Round u ys zs (u.fr l) e r ∧
          Post u l (body.writes ++ post.writes) ty i k fuel (.inside b c) r out := by
      obtain ⟨_,_,_,_,ok,sy,ns,eq⟩ :=
        unpack_ok (writes := body.writes) ⟨sync,names⟩ hu ⟨rest,pk⟩ (machineFor u.p)
      rw [eq] at go
      obtain ⟨_,p,h⟩ := last al True.intro sy ns (.post c.vars) c.label .outside k ok go
      cases h.prepend rest with
      | normal al' rest' sy' ns' hc' run' => exact ⟨_,.step ex p,.normal al' rest' sy' ns' hc' run'⟩
      | returned _ rep => exact False.elim rep
      | reverted => exact ⟨_,.postRevert ex p,.reverted⟩
      | forbidden hp => exact ⟨_,.postStatic ex p,.forbidden hp⟩
    obtain ⟨_,ex,h⟩ := first align True.intro sync names ty (.there i) control
      (Internal.resume vs .here) ha arm
    dsimp only [control] at h
    cases h with
    | normal al rest sy _ send path =>
      obtain ⟨_,pk,rfl⟩ := resumed sy send path
      exact advance (.inl ex) al rest pk run
    | continued al rest pk => exact advance (.inr ex) al rest pk run
    | broke al rest pk =>
      cases run
      exact ⟨_,.leave ex,.broke al (fun n hn => rest n (fun j => hn (List.mem_append_left _ j))) pk⟩
    | returned al rep => cases run; exact ⟨_,.ret ex,.returned al rep⟩
    | reverted => cases run; exact ⟨_,.rev ex,.reverted⟩
    | forbidden hp => cases run; exact ⟨_,.deny ex,.forbidden hp⟩

theorem for_ok {init : Block} {xs : List Stele.Stmt}
    (setup : Correct u init (Seq u xs)) (read : Reads u f x)
    (last : Correct u post (Seq u zs)) (first : Correct u body (Seq u ys)) :
    Correct u (forBlock init f post body) (S u (.for xs x zs ys)) := by
  intro l e t align _ Γ D s ρ sync names ty i ctrl k d fuel out hc run
  obtain ⟨_,ex,h⟩ := setup align True.intro sync names ty i .outside
    (fun s => (loopBlock f (withPost body post)).run s (.result ty i) ctrl k) hc run
  cases h with
  | returned al rep => exact ⟨_,.forInitReturn ex,.returned al rep⟩
  | reverted => exact ⟨_,.forInitRevert ex,.reverted⟩
  | forbidden hp => exact ⟨_,.forInitStatic ex,.forbidden hp⟩
  | normal al rest sy ns ok go =>
    obtain ⟨_,ex',h'⟩ := iterate_ok forRules read (withPost_ok first last)
      al True.intro sy ns ty i ctrl k ok go
    exact ⟨_,.for ex ex',h'.prepend rest⟩

end SteleBridge.Elab
