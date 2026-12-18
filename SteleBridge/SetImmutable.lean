import SteleBridge.Basic
import SteleBridge.Immutable

/-! # Constructor assignments to immutable bindings

Private locals track the evolving constructor store. A validated
assignment preserves both the scope relation and the type of every
declared immutable, including declarations not used by the runtime.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd prod)

theorem Data.private_get (l : Data) (n : String) :
    l.get? (privateName n) = l.imms.get? n := by
  rw [Data.get?, if_pos (secret_private n)]
  have tail : (privateName n).toByteArray.extract 1 (privateName n).toByteArray.size = n.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,ByteArray.size,
      ← Array.length_toList]
    simp [privateName]
  rw [tail,String.fromUTF8?,dif_pos n.isValidUTF8]
  rfl

private theorem private_eq {k n : String} (h : secret k = true)
    (hn : String.fromUTF8? (k.toByteArray.extract 1 k.toByteArray.size) = some n) :
    k = privateName n := by
  rw [String.fromUTF8?] at hn
  split at hn
  · cases hn
    apply String.toByteArray_inj.mp
    apply ByteArray.ext
    apply Array.toList_inj.mp
    have eq : k.toByteArray.data.toList.head? = some 35 := by
      rw [List.head?_eq_getElem?, Array.getElem?_toList]
      exact eq_of_beq h
    obtain ⟨xs,hx⟩ := List.head?_eq_some_iff.mp eq
    have conv (a : ByteArray) (h : a.IsValidUTF8) : (String.fromUTF8 a h).toByteArray = a := rfl
    have unfoldName (s : String) : (privateName s).toByteArray.data.toList = 35 :: s.toByteArray.data.toList := by
      simp [privateName]
    rw [unfoldName,conv,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,ByteArray.size,
      ← Array.length_toList,hx]
    simp
  · contradiction

private theorem private_frame (l : Data) (n : String) (x : Stele.Value) :
    Rest [privateName n] l {l with imms := l.imms.insert n x} := by
  intro j h
  unfold Data.get?
  split
  · rename_i yes
    cases v : String.fromUTF8? (j.toByteArray.extract 1 j.toByteArray.size) with
    | none => rfl
    | some m =>
      have ne : n ≠ m := by
        rintro rfl
        exact h (by simp [private_eq yes v])
      simp [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,ne]
  · rfl

private theorem push_private {Γ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ} {l : Data}
    (h : Sync s ρ l) (v : Param) {n x} (rep : Represents v.ty n x) :
    Sync (Internal.pushVar ⟨privateName v.name,v.ty⟩ s) (n,ρ)
      {l with imms := l.imms.insert v.name x} := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨x,by dsimp only; rw [Data.private_get]; simp,rep⟩
  obtain ⟨⟨p,j⟩,hmem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hmem,ne⟩ := List.mem_filter.mp hmem
  obtain ⟨y,hy,hv⟩ := h _ hmem
  refine ⟨y,(private_frame l v.name x p.name (by simpa using ne)).trans hy,?_⟩
  rw [Builder.lookup_embed]
  change Represents p.ty (All.lookup ((Thin.id Γ).select ρ) j) y
  rw [Thin.selectId]
  exact hv

theorem decl_type {c : Stele.ContractDecl} {q : Stele.ImmutableDecl}
    (uniq : (c.immutables.map Stele.ImmutableDecl.name).Nodup) (member : q ∈ c.immutables) :
    Stele.immutableType? c q.name = some q.ty := by
  unfold Stele.immutableType?
  generalize c.immutables = ds at *
  induction ds with
  | nil => cases member
  | cons d ds ih =>
    have nd := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp member with rfl|later
    · simp
    · have ne : d.name ≠ q.name := fun eq =>
        nd.1 (List.mem_map.mpr ⟨q,later,eq.symm⟩)
      simpa [List.find?_cons,ne] using ih nd.2 later

set_option backward.match.sparseCases false in
theorem fit_of_rep {t ty n x} (sc : Ingest.scalar t = .ok ty) (rep : Represents ty n x) :
    Stele.elemValueFits t x = true := by
  obtain ⟨hlt,dec⟩ := rep
  cases t <;> try cases sc
  · rw [Decode.unpack] at dec
    split at dec <;> cases dec
    rfl
  · rw [Decode.unpack] at dec
    split at dec <;> cases dec
    rfl
  rename_i i
  cases i with
  | sint => cases sc
  | uint bits =>
    change (if bits.val = 256 then Except.ok Frontend.Stele.Ty.uint256 else .error "expected uint256") = .ok ty at sc
    split at sc
    · rename_i heq
      cases sc
      rw [Decode.unpack] at dec
      cases dec
      change decide (0 ≤ (↑n : Int) ∧ (↑n : Int) < 2 ^ bits.val) = true
      rw [heq]
      apply decide_eq_true
      exact ⟨by omega, by exact_mod_cast hlt⟩
    · contradiction

set_option backward.match.sparseCases false in
theorem setImmutable_ok {u : Site} {d : Param} {f : Eval} {v : Stele.Expr} {pre : Assume}
    (member : d ∈ u.b.immutables) (ctor : u.b.ctor = true) (read : Reads u f v pre) :
    Correct u (setLocal (privateName d.name) f (some d.ty) true) (S u (.setImmutable d.name v)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k z fuel out hc run
  let n := privateName d.name
  rcases word_ok read align valid sync (D := D) (fun j b p => do
    Internal.check d.ty b
    return Sonatina.Frontend.letBind p (← k (pushVar ⟨n,b⟩ (Internal.shift j s)))) hc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,p,d',ρ',x,ok,sel,eq,rep,path⟩
  · exact ⟨_,.setImmutableRevert eq,.reverted⟩
  cases ch : Internal.check d.ty b <;> rw [ch] at ok
  · cases ok
  cases tail : k (pushVar ⟨n,b⟩ (Internal.shift j s)) <;> rw [tail] at ok <;> cases ok
  rw [Builder.cmd_letBind] at path
  obtain ⟨a,decl,sc⟩ := u.immTy d member
  rw [← goodCheck ch] at rep
  have fit := fit_of_rep sc rep
  have maintain : Stele.immutablesFit u.c (l.imms.insert d.name x) := by
    intro q hq
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    by_cases same : d.name = q.name
    · have h := decl_type u.nodup hq
      rw [← same,decl] at h
      rw [if_pos (beq_iff_eq.mpr same),← Option.some.inj h]
      exact ⟨x,rfl,fit⟩
    · rw [if_neg (fun h => same (eq_of_beq h)), ← Std.HashMap.get?_eq_getElem?]
      exact align.immutable ctor q hq
  have hty := goodCheck ch
  subst b
  exact ⟨_,.setImmutable eq decl fit,.normal (align.set ctor _ maintain)
    (private_frame l d.name x) (push_private (sync.shift j sel) d rep)
    ((names.shift j).pushVar _) tail path⟩

end SteleBridge.Elab
