import Sonatina.EvmLower
import Sonatina.Control
import Sonatina.ListingTypedForm

/-!
# The equations of the lowering of a wiring diagram

The lowering functions of `Sonatina.EvmLower` are partial. Each theorem with the suffix
`_eq_some` gives the parts of the code that a lowering function returns: the code of a route
(`transfer_eq_some`), of an operation box (`opBoxCode_eq_some`, `sharedBoxCode_eq_some`,
`afterCase_eq_some`), of a branch box (`branchCase_eq_some`), and of a diagram
(`lowerDiagram_eq_some`). `concatCases_nth` gives the code of one case as a part of the code of
a list of cases. `boxLanding_branch` and `boxLanding_op` give the landing of a destination at a
box.

The theorems on lists of values relate the sources of a route to the words of the stack
(`pullPorts_gather`, `gather_stackIndex`).

The listing of a lowered diagram passes the checks of `listingOk`: it has a type
(`lowerDiagram_wellShaped`), it binds no label two times (`lowerDiagram_binders_nodup`), it
binds each label that it has a reference to (`lowerDiagram_references`), each of its return
points has each reference one time (`lowerDiagram_returns_nodup`), and its size is below
`2 ^ 16` (`lowerDiagram_size`). The listing has a typed form with no import
(`lowerDiagram_typedForm`).
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower

/-! ### Lists of values -/

/-- The two parts of a split are the first `k` elements and the other elements. -/
theorem splitAt_eq {α : Type} : ∀ (k : Nat) (xs : List α),
    WiringDiagram.splitAt k xs = (xs.take k, xs.drop k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
      simp only [WiringDiagram.splitAt, splitAt_eq k xs, List.take_succ_cons,
        List.drop_succ_cons]

/-- The element of a mapped list is the map of the element. -/
theorem nth?_map {α β : Type} (f : α → β) : ∀ (xs : List α) (i : Nat),
    nth? (xs.map f) i = (nth? xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => nth?_map f xs i

/-- An index with an element is below the length. -/
theorem nth?_lt {α : Type} : ∀ {xs : List α} {i : Nat} {x : α}, nth? xs i = some x →
    i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, i + 1, _, h => Nat.succ_lt_succ (nth?_lt (xs := xs) h)

/-- The pull of a list of ports with a first port. -/
theorem pullPorts_cons {α : Type} (i : Nat) (P : List Nat) (L : List α) :
    PolyMap.pullPorts (i :: P) L =
      match nth? L i with
      | none => none
      | some x =>
          match PolyMap.pullPorts P L with
          | none => none
          | some xs => some (x :: xs) := by
  unfold PolyMap.pullPorts
  rw [List.mapM_cons]
  cases nth? L i with
  | none => rfl
  | some x =>
    cases List.mapM (fun i => nth? L i) P with
    | none => rfl
    | some xs => rfl

/-- The words of the values that a pull of ports gives are the words of the source at the
ports, and each port is an index of the source. -/
theorem pullPorts_gather {α : Type} (enc : α → Nat) : ∀ {P : List Nat} {L D : List α},
    PolyMap.pullPorts P L = some D →
      D.map enc = gather (L.map enc) P ∧ ∀ i ∈ P, i < L.length
  | [], L, D, h => by
      cases h
      exact ⟨rfl, fun i hi => by cases hi⟩
  | i :: P, L, D, h => by
      rw [pullPorts_cons] at h
      cases hx : nth? L i with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        cases hxs : PolyMap.pullPorts P L with
        | none => rw [hxs] at h; cases h
        | some xs =>
          rw [hxs] at h
          cases h
          obtain ⟨ih, hlt⟩ := pullPorts_gather enc hxs
          refine ⟨?_, ?_⟩
          · show enc x :: xs.map enc = nthD (L.map enc) i 0 :: gather (L.map enc) P
            rw [ih]
            unfold nthD
            rw [nth?_map, hx]
            rfl
          · intro j hj
            cases List.mem_cons.mp hj with
            | inl hji => rw [hji]; exact nth?_lt hx
            | inr hjP => exact hlt j hjP

/-- An element of the second part of a list, at its index after the length of the first. -/
theorem nthD_append_add {α : Type} (xs ys : List α) (i : Nat) (d : α) :
    nthD (xs ++ ys) (xs.length + i) d = nthD ys i d := by
  unfold nthD
  rw [nth?_append_add]

/-- An element of the first part of a list, at an index below its length. -/
theorem nthD_append_lt {α : Type} (xs ys : List α) {i : Nat} (d : α) (h : i < xs.length) :
    nthD (xs ++ ys) i d = nthD xs i d := by
  unfold nthD
  rw [nth?_append_of_some ys (nth?_nthD xs i d h), nth?_nthD xs i d h]

/-- The words of the vector `bypass ++ outs` at a list of indices are the words of the stack
`outs ++ bypass` at the stack indices. -/
theorem gather_stackIndex (byp outs : List Nat) {P : List Nat}
    (hP : ∀ i ∈ P, i < byp.length + outs.length) :
    gather (outs ++ byp) (P.map (stackIndex byp.length outs.length)) = gather (byp ++ outs) P := by
  unfold gather
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt := hP i hi
  show nthD (outs ++ byp) (stackIndex byp.length outs.length i) 0 = nthD (byp ++ outs) i 0
  unfold stackIndex
  by_cases hb : i < byp.length
  · rw [if_pos hb, Nat.add_comm, nthD_append_add, nthD_append_lt _ _ _ hb]
  · rw [if_neg hb]
    have hi' : i = byp.length + (i - byp.length) := by omega
    rw [nthD_append_lt _ _ _ (by omega)]
    conv => rhs; rw [hi', nthD_append_add]

/-! ### The equations of the lowering -/

section Equations

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The code of the cases of a list has the code of each case as a part. -/
theorem concatCases_nth {α : Type} {f : Nat → α → Option (List (Point evmTarget EvmLabel))} :
    ∀ {m₀ : Nat} {xs : List α} {cs : List (Point evmTarget EvmLabel)},
      concatCases f m₀ xs = some cs → ∀ {j : Nat} {x : α}, nth? xs j = some x →
        ∃ X c Y, cs = X ++ c ++ Y ∧ f (m₀ + j) x = some c
  | _, [], _, _, _, _, hx => by cases hx
  | m₀, y :: xs, cs, h, j, x, hx => by
      simp only [concatCases] at h
      cases hc : f m₀ y with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        cases hcs : concatCases f (m₀ + 1) xs with
        | none => rw [hcs] at h; cases h
        | some cs' =>
          rw [hcs] at h
          cases h
          cases j with
          | zero =>
            cases hx
            exact ⟨[], c, cs', rfl, hc⟩
          | succ j =>
            obtain ⟨X, c', Y, rfl, hf⟩ := concatCases_nth hcs (j := j) hx
            refine ⟨c ++ X, c', Y, by simp only [List.append_assoc], ?_⟩
            rwa [show m₀ + (j + 1) = m₀ + 1 + j by omega]

/-- The code of the route at an index is the code of a route of the list. -/
theorem transferAt_eq_some {w : WiringDiagram S} {b q : Nat} {routes : List (Option WireRoute)}
    {idx : Nat} {tc : List (Point evmTarget EvmLabel)}
    (h : transferAt w b q routes idx = some tc) :
    ∃ r, nth? routes idx = some (some r) ∧ transfer w b q r = some tc := by
  unfold transferAt at h
  split at h
  · cases h
  · cases h
  · rename_i r hr
    exact ⟨r, hr, h⟩

/-- The code of a route is a shuffle and the jump of the landing of its destination, with the
checks of the number of the sources and of the depth of the stack. -/
theorem transfer_eq_some {w : WiringDiagram S} {b q : Nat} {r : WireRoute}
    {tc : List (Point evmTarget EvmLabel)} (h : transfer w b q r = some tc) :
    ∃ lg sc jc, landing w r.dest = some lg ∧ r.portSrc.length = lg.bypass + lg.ins ∧
      b + q + r.portSrc.length + 2 ≤ 1024 ∧
      shuffle (b + q) ((lg.order r.portSrc).map (stackIndex b q)) = some sc ∧
      lg.jump = some jc ∧ tc = plainPoints sc ++ jc := by
  unfold transfer at h
  cases hlg : landing w r.dest with
  | none => rw [hlg] at h; cases h
  | some lg =>
    rw [hlg] at h
    simp only at h
    split at h
    · rename_i hcond
      cases hsh : shuffle (b + q) ((lg.order r.portSrc).map (stackIndex b q)) with
      | none => rw [hsh] at h; cases h
      | some sc =>
        rw [hsh] at h
        cases hj : lg.jump with
        | none => rw [hj] at h; cases h
        | some jc =>
          rw [hj] at h
          cases h
          exact ⟨lg, sc, jc, rfl, hcond.1, hcond.2, hsh, hj, rfl⟩
    · cases h

/-- The code of an operation box with one bypass case: its label, the code of the operation,
and the code of its route. -/
theorem opBoxCode_eq_some {ops : OpCode S} {w : WiringDiagram S} {i : Nat} {o : S.Op}
    {B : List Ty} {routes : List (Option WireRoute)} {c : List (Point evmTarget EvmLabel)}
    (h : opBoxCode ops w i o B routes = some c) :
    ∃ tc, (S.inVals o).length + ops.extra o + B.length ≤ 1024 ∧
      transferAt w B.length (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
      c = .label (boxLabel i 0 ((S.inVals o).length + B.length)) ::
        (ops.code o (Entry.words B.length) (.inner i) ++ tc) := by
  unfold opBoxCode at h
  split at h
  · rename_i hdepth
    split at h
    · cases h
    · rename_i tc htc
      cases h
      exact ⟨tc, hdepth, htc, rfl⟩
  · cases h

/-- The code after a box with shared code, for one bypass case: its label and the code of the
route of the case. -/
theorem afterCase_eq_some {w : WiringDiagram S} {i : Nat} {o : S.Op} {b : Nat}
    {routes : List (Option WireRoute)} {m : Nat} {B : List Ty}
    {c : List (Point evmTarget EvmLabel)} (h : afterCase w i o b routes m B = some c) :
    B.length = b ∧ ∃ tc, transferAt w b (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some tc ∧
      c = .label (afterLabel i m ((S.outVals o).length + b)) :: tc := by
  unfold afterCase at h
  split at h
  · rename_i hb
    split at h
    · cases h
    · rename_i tc htc
      cases h
      exact ⟨hb, tc, htc, rfl⟩
  · cases h

/-- The code of an operation box with shared code: its label, the code of the operation, the
return, and the code after the box for each bypass case. -/
theorem sharedBoxCode_eq_some {ops : OpCode S} {w : WiringDiagram S} {i : Nat} {o : S.Op}
    {b : Nat} {cases : List (List Ty)} {routes : List (Option WireRoute)}
    {c : List (Point evmTarget EvmLabel)} (h : sharedBoxCode ops w i o b cases routes = some c) :
    ∃ rc ac, (S.inVals o).length + ops.extra o + (b + 1) ≤ 1024 ∧
      returnCode (afterLabels i ((S.outVals o).length + b) 0 cases) (S.outVals o).length =
        some rc ∧
      concatCases (afterCase w i o b routes) 0 cases = some ac ∧
      c = .label (sharedLabel i (S.inVals o).length ((S.outVals o).length + b) b) ::
        (ops.code o (.ret ((S.outVals o).length + b) :: Entry.words b) (.inner i) ++
          (rc ++ ac)) := by
  unfold sharedBoxCode at h
  split at h
  · rename_i hdepth
    split at h
    · cases h
    · rename_i rc hrc
      split at h
      · cases h
      · rename_i ac hac
        cases h
        exact ⟨rc, ac, hdepth, hrc, hac, rfl⟩
  · cases h

/-- The code of a bypass case of a branch box: its label, the jump on the flag, the code of the
route of a false flag, the label of a true flag, and the code of its route. -/
theorem branchCase_eq_some {w : WiringDiagram S} {i : Nat} {boolTy : Ty}
    {routes : List (Option WireRoute)} {m : Nat} {B : List Ty}
    {c : List (Point evmTarget EvmLabel)} (h : branchCase w i boolTy routes m B = some c) :
    ∃ tT tF, B.length + 2 ≤ 1024 ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
      c = .label (boxLabel i m (1 + B.length)) :: .jump .iftrue (takenLabel i m B.length) ::
        (tF ++ .label (takenLabel i m B.length) :: tT) := by
  unfold branchCase at h
  split at h
  · rename_i hdepth
    split at h
    · cases h
    · rename_i tT htT
      split at h
      · cases h
      · rename_i tF htF
        cases h
        exact ⟨tT, tF, hdepth, htT, htF, rfl⟩
  · cases h

/-- The listing of a lowered diagram: the code of the entry route, the code of the boxes, and
the label of the exit, with the checks of the listing. -/
theorem lowerDiagram_eq_some {ops : OpCode S} {w : WiringDiagram S}
    {l : List (Point evmTarget EvmLabel)} (h : lowerDiagram ops w = some l) :
    ∃ ec bc, transferAt w 0 (w.outerIn.portCount 0) w.entry 0 = some ec ∧
      concatCases (lowerBox ops w) 0 w.boxes = some bc ∧
      l = ec ++ (bc ++ [.label (exitLabel w)]) ∧
      listingOk (Entry.words (w.outerIn.portCount 0)) (Entry.words (w.outerOut.portCount 0))
        l = true := by
  unfold lowerDiagram at h
  split at h
  · split at h
    · cases h
    · rename_i ec hec
      split at h
      · cases h
      · rename_i bc hbc
        split at h
        · rename_i hok
          cases h
          exact ⟨ec, bc, hec, hbc, rfl, hok⟩
        · cases h
  · cases h

/-! ### Landings -/

/-- The sources in the order of a landing have the number of the sources. -/
theorem EvmLower.Landing.length_order (lg : Landing) (P : List Nat) :
    (lg.order P).length = P.length := by
  unfold Landing.order
  cases lg.ret with
  | none =>
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  | some _ =>
    simp only [List.length_append, length_rotateOnce, List.length_drop, List.length_take]
    omega

/-- Each source in the order of a landing is a source. -/
theorem EvmLower.Landing.mem_order {lg : Landing} {P : List Nat} {i : Nat}
    (h : i ∈ lg.order P) :
    i ∈ P := by
  unfold Landing.order at h
  cases hret : lg.ret with
  | none =>
    rw [hret] at h
    cases List.mem_append.mp h with
    | inl hd => exact List.mem_of_mem_drop hd
    | inr ht => exact List.mem_of_mem_take ht
  | some _ =>
    rw [hret] at h
    cases List.mem_append.mp h with
    | inl hd => exact List.mem_of_mem_drop (mem_rotateOnce.mp hd)
    | inr ht => exact List.mem_of_mem_take ht

/-- The landing of a bypass case of a branch box. -/
theorem boxLanding_branch {i m : Nat} {bspec : BoxSpec S} {boolTy : Ty} {lg : Landing}
    (hkind : bspec.kind = .branch boolTy) (h : boxLanding i m bspec = some lg) :
    ∃ B, nth? bspec.bypass m = some B ∧
      lg = ⟨boxLabel i m (1 + B.length), B.length, 1, none⟩ := by
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  unfold boxLanding at h
  cases hB : nth? bypass m with
  | none => simp only [hB] at h; cases h
  | some B =>
    simp only [hB] at h
    cases h
    exact ⟨B, rfl, rfl⟩

/-- The landing of a bypass case of an operation box: the label of the box for one bypass
case, and the label of the shared code with the label after the box for more cases. -/
theorem boxLanding_op {i m : Nat} {bspec : BoxSpec S} {o : S.Op} {lg : Landing}
    (hkind : bspec.kind = .op o) (h : boxLanding i m bspec = some lg) :
    ∃ B, nth? bspec.bypass m = some B ∧
      ((∃ B₀, bspec.bypass = [B₀] ∧
          lg = ⟨boxLabel i 0 ((S.inVals o).length + B₀.length), B.length,
            (S.inVals o).length, none⟩) ∨
        (∃ B₀ B₁ Bs, bspec.bypass = B₀ :: B₁ :: Bs ∧
          lg = ⟨sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length) B₀.length,
            B.length, (S.inVals o).length,
            some (afterLabel i m ((S.outVals o).length + B₀.length))⟩)) := by
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  unfold boxLanding at h
  cases hB : nth? bypass m with
  | none => simp only [hB] at h; cases h
  | some B =>
    simp only [hB] at h
    cases bypass with
    | nil => cases hB
    | cons B₀ rest =>
      cases rest with
      | nil =>
        cases h
        exact ⟨B, rfl, .inl ⟨B₀, rfl, rfl⟩⟩
      | cons B₁ Bs =>
        cases h
        exact ⟨B, rfl, .inr ⟨B₀, B₁, Bs, rfl, rfl⟩⟩

end Equations

/-! ### The listing of a lowered diagram -/

section Checked

variable {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S} {w : WiringDiagram S}
  {l : List (Point evmTarget EvmLabel)}

/-- A list that passes the check `distinct` has no element two times. -/
theorem distinct_nodup {α : Type} [DecidableEq α] : ∀ {xs : List α},
    distinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, distinct_nodup h.2⟩

/-- The checks of the listing of a lowered diagram. -/
theorem lowerDiagram_listingOk (h : lowerDiagram ops w = some l) :
    listingOk (Entry.words (w.outerIn.portCount 0)) (Entry.words (w.outerOut.portCount 0))
      l = true := by
  obtain ⟨_, _, _, _, _, hok⟩ := lowerDiagram_eq_some h
  exact hok

/-- The listing of a lowered diagram has a type from the words of the input case to the words
of the output case. -/
theorem lowerDiagram_wellShaped (h : lowerDiagram ops w = some l) :
    wellShaped Prod.snd (Entry.words (w.outerIn.portCount 0))
      (Entry.words (w.outerOut.portCount 0)) l = true := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true] at hok
  exact hok.1.1.1.1.1

/-- The listing of a lowered diagram binds no key two times. -/
theorem lowerDiagram_keys_nodup (h : lowerDiagram ops w = some l) :
    ((binders l).map Prod.fst).Nodup := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true] at hok
  exact distinct_nodup hok.1.1.1.1.2

/-- The listing of a lowered diagram binds no label two times. -/
theorem lowerDiagram_binders_nodup (h : lowerDiagram ops w = some l) : (binders l).Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ hne hab => hne (congrArg Prod.fst hab))
    (lowerDiagram_keys_nodup h)

/-- The listing of a lowered diagram binds each label that it has a reference to. -/
theorem lowerDiagram_references (h : lowerDiagram ops w = some l) :
    ∀ ℓ ∈ references l, ℓ ∈ binders l := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hok
  exact hok.1.1.1.2

/-- A listing that passes the check `returnsDistinct` has each reference of a return point one
time. -/
theorem returnsDistinct_nodup : ∀ {l : List (Point evmTarget EvmLabel)},
    returnsDistinct l = true →
      ∀ (p : evmTarget.Plain) (ℓs : List EvmLabel), Point.ret p ℓs ∈ l → ℓs.Nodup
  | [], _, _, _, h => by cases h
  | .plain _ :: l, hd, p, ℓs, h => by
      cases h with
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd p ℓs h'
  | .jump _ _ :: l, hd, p, ℓs, h => by
      cases h with
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd p ℓs h'
  | .label _ :: l, hd, p, ℓs, h => by
      cases h with
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd p ℓs h'
  | .ret _ _ :: l, hd, p, ℓs, h => by
      simp only [returnsDistinct, Bool.and_eq_true] at hd
      cases h with
      | head => exact distinct_nodup hd.1
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd.2 p ℓs h'

/-- Each return point of the listing of a lowered diagram has each of its references one
time. -/
theorem lowerDiagram_returns_nodup (h : lowerDiagram ops w = some l) :
    ∀ (p : evmTarget.Plain) (ℓs : List EvmLabel), Point.ret p ℓs ∈ l → ℓs.Nodup := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true] at hok
  exact returnsDistinct_nodup hok.1.1.2

/-- The listing of a lowered diagram has a typed form from the words of the input case to the
words of the output case, and the interface of the typed form has no import. -/
theorem lowerDiagram_typedForm (h : lowerDiagram ops w = some l) :
    ∃ (K : Intf EvmLabel)
      (b : Bytecode evmTarget Prod.snd (Entry.words (w.outerIn.portCount 0))
        (Entry.words (w.outerOut.portCount 0)) K),
      Bytecode.ofListing Prod.snd (Entry.words (w.outerIn.portCount 0))
        (Entry.words (w.outerOut.portCount 0)) l = some ⟨K, b⟩ ∧ K.imp = [] :=
  Bytecode.ofListing_closed_of_wellShaped (lowerDiagram_wellShaped h)
    (lowerDiagram_binders_nodup h) (lowerDiagram_returns_nodup h) (lowerDiagram_references h)

/-- The listing of a lowered diagram binds no key of the code around a diagram. -/
theorem lowerDiagram_binders_inner (h : lowerDiagram ops w = some l) :
    ∀ ℓ ∈ binders l, ℓ.1.isOuter = false := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
  exact hok.1.2

/-- The size of the listing of a lowered diagram is below `2 ^ 16`. -/
theorem lowerDiagram_size (h : lowerDiagram ops w = some l) : listingSize l < 2 ^ 16 := by
  have hok := lowerDiagram_listingOk h
  simp only [listingOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

/-- A listing around the listing of a lowered diagram binds no label two times, when the code
around the diagram binds no label two times and each key that it binds is a key of the code
around a diagram. -/
theorem lowerDiagram_nodup_around (h : lowerDiagram ops w = some l)
    {pre post : List (Point evmTarget EvmLabel)}
    (hnodup : (binders pre ++ binders post).Nodup)
    (houter : ∀ ℓ ∈ binders pre ++ binders post, ℓ.1.isOuter = true) :
    (binders (pre ++ l ++ post)).Nodup := by
  have hl := lowerDiagram_binders_nodup h
  have hinner := lowerDiagram_binders_inner h
  obtain ⟨hpre, hpost, hpp⟩ := List.nodup_append.mp hnodup
  have hne : ∀ a ∈ binders pre ++ binders post, ∀ b ∈ binders l, a ≠ b := by
    intro a ha b hb hab
    have h₁ := houter a ha
    rw [hab, hinner b hb] at h₁
    cases h₁
  rw [binders_append, binders_append]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hpre, hl, ?_⟩, hpost, ?_⟩
  · exact fun a ha b hb => hne a (List.mem_append_left _ ha) b hb
  · intro a ha b hb
    cases List.mem_append.mp ha with
    | inl ha' => exact hpp a ha' b hb
    | inr ha' => exact fun hab => hne b (List.mem_append_right _ hb) a ha' hab.symm

end Checked

end Sonatina
