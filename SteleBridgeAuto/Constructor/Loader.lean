import SteleBridgeAuto.Constructor.Image

/-! # Loading a thinned constructor environment -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Sonatina Sonatina.Typed Sonatina.Typed.Lower Sonatina.Binding
open SonatinaExamples.Stele.Constructor Frontend.Stele Frontend.Stele.Constructor

variable {pc stop h n : Nat} {code : List Opcode} {cd : CallData} {allowed : Access → Prop}
  {xs : List Nat} {template args : Bytes} {w : World}

def wordAt (args : Bytes) (n : Nat) := readBE 32 (args.drop n)

theorem arg_run (shape : Placed (argument ((encode code).length + template.length) h
      (.argument n)) code pc stop ⟨⟩)
    (tail : cd.codeTail = template ++ args) (height : xs.length = h)
    (fit : (encode code).length + template.length + n < 65536) :
    ∃ g dst, Machine.ReachesIn cd code allowed ⟨pc,xs,w⟩ g
      ⟨stop,wordAt args n :: xs,dst⟩ ∧
      dst.storage = w.storage ∧ dst.transient = w.transient ∧ dst.logs = w.logs := by
  obtain ⟨_,copy,last⟩ := shape.before
  obtain ⟨_,zero,load⟩ := last.before
  obtain ⟨g,a⟩ := copy_run (cd := cd) (allowed := allowed) w copy height (by decide) fit (by decide)
  let tmp := copied w 0 32 (codeSlice cd code ((encode code).length + template.length + n) 32)
  have b := Runs.push0 (cd := cd) height tmp zero
  obtain ⟨_,_,c⟩ := RunsWith.mload (cd := cd) (allowed := allowed) (x := 0) height tmp load
  have eq : memReadWord tmp.memory 0 = wordAt args n := loadWindow _ tail (code := code)
  rw [eq] at c
  exact ⟨_,_,(a.trans (b.mono fun _ h => h.elim)).trans c,rfl,rfl,rfl⟩

def ValidInput (base : Nat) (xs : Bindings) : Prop :=
  ∀ n p, (p,Frontend.Stele.Constructor.Input.argument n) ∈ xs → base+n < 65536

theorem valid_input (d : Decl) (base : Nat) (fit : base + 32*d.params.length ≤ 49152) :
    ValidInput base d.inputs := by
  intro n p h
  rcases List.mem_append.mp h with h | h
  · have ranges (ps : List Param) (k : Nat) (h : (p,.argument n) ∈ arguments k ps) :
        n < k + 32*ps.length := by
      induction ps generalizing k with
      | nil => cases h
      | cons q ps ih =>
        rw [arguments, List.mem_cons] at h
        rw [List.length_cons]
        rcases h with eq|tail
        · cases eq; omega
        · specialize ih _ tail; omega
    have upper := ranges _ _ h
    omega
  · obtain ⟨_,_,e⟩ := List.mem_map.mp h
    cases e

theorem loader_run (inputs : Bindings) (tail : cd.codeTail = template ++ args)
    (valid : ValidInput ((encode code).length + template.length) inputs)
    {Γ : Internal.Ctx} (thin : Thin Γ (ctx inputs))
    (shape : Placed (loader ((encode code).length + template.length) inputs thin) code pc stop ⟨⟩) :
    ∃ g dst, Machine.ReachesIn cd code allowed ⟨pc,[],w⟩ g
      ⟨stop, stack (thin.select (initial (wordAt args) inputs)),dst⟩ ∧
      dst.storage = w.storage ∧ dst.transient = w.transient ∧ dst.logs = w.logs := by
  induction inputs generalizing Γ stop with
  | nil =>
    cases thin
    cases Placed.skip shape
    exact ⟨0,w,.refl _,rfl,rfl,rfl⟩
  | cons v inputs ih =>
    rcases v with ⟨p,x⟩
    have sub : ValidInput ((encode code).length + template.length) inputs := fun n q h => valid n q (.tail _ h)
    change Thin Γ (W :: ctx inputs) at thin
    cases thin with
    | skip thin => exact ih sub thin shape
    | keep thin =>
      obtain ⟨_,l,r⟩ := Placed.before shape
      obtain ⟨_,dst,run,s,t,f⟩ := ih sub thin l
      have height := stack_length (thin.select (initial (wordAt args) inputs))
      cases x with
      | zero =>
        exact ⟨_,_,run.trans ((Runs.push0 (cd := cd) height dst r).mono fun _ h => h.elim),s,t,f⟩
      | argument n =>
        obtain ⟨_,_,go,a,b,c⟩ := arg_run (allowed := allowed) (w := dst) r tail height
          (valid n p (.head _))
        exact ⟨_,_,run.trans go,a.trans s,b.trans t,c.trans f⟩

end SteleBridge.Creation
