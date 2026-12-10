import Sonatina.EvmLower
import Sonatina.ListingTypedForm
import Sonatina.ListNat

/-!
# The equations of the lowering of a wiring diagram

The lowering functions of `Sonatina.EvmLower` are partial. Each definition with the suffix
`_eq_some` gives the parts of the code that a lowering function returns, as data, with the
equations of the parts: the code of a route (`transfer_eq_some`), of an operation box
(`opBoxCode_eq_some`, `sharedBoxCode_eq_some`, `afterCase_eq_some`), of a branch box
(`branchCase_eq_some`), and of a diagram (`lowerDiagram_eq_some`). `concatCases_nth` gives the
code of one case as a part of the code of a list of cases. `boxLanding_branch` and
`boxLanding_op` give the landing of a destination at a box.

The value of each definition is a chain of dependent pairs `(x₁ : _) ×' … ×' (xₙ : _) ×' P`:
the parts `x₁, …, xₙ` and the proposition `P` of their equations. Each part is the result of a
match on the result of a lowering function, so it computes on a closed diagram, with no use of
the proof of the hypothesis. `boxLanding_op` has two alternatives, and its value has a sum
`⊕'` of two such chains.

The theorems on lists of values relate the sources of a route to the words of the stack
(`pullPorts_gather`, `gather_stackIndex`).

The listing of a lowered diagram passes the checks of `listingOk` (`lowerDiagram_listingOk`):
it is well-shaped (`lowerDiagram_wellShaped`), binds no label two times
(`lowerDiagram_binders_nodup`), binds every label it references (`lowerDiagram_references`),
has distinct references on each return point (`lowerDiagram_returns_nodup`), binds no key of
the code around a diagram (`lowerDiagram_binders_inner`), has size below `2 ^ 16`
(`lowerDiagram_size`), and therefore has a closed typed form (`lowerDiagram_typedForm`).
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower ListNat

/-! ### Lists of values -/

/-- The two parts of a split are the first `k` elements and the other elements. -/
theorem splitAt_eq {α : Type} : ∀ (k : Nat) (xs : List α),
    WiringDiagram.splitAt k xs = (xs.take k, xs.drop k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => by
      show (match WiringDiagram.splitAt k xs with | (l, r) => (x :: l, r)) =
        (x :: xs.take k, xs.drop k)
      rw [splitAt_eq k xs]

/-- The element of a mapped list is the map of the element. -/
theorem nth?_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    nth? (xs.map f) i = (nth? xs i).map f :=
  nth?_map_eq f xs i

/-- An index with an element is below the length. -/
theorem nth?_lt {α : Type} {xs : List α} {i : Nat} {x : α} (h : nth? xs i = some x) :
    i < xs.length :=
  nth?_lt_len h

/-- The loop of `List.mapM` in `Option` from a list of results `bs`: no result when the loop
from no results has none, and the results of the loop from no results after `bs` in reverse
order. -/
theorem mapM_loop_option {α β : Type} (f : α → Option β) : ∀ (as : List α) (bs : List β),
    List.mapM.loop f as bs =
      match List.mapM.loop f as [] with
      | none => none
      | some xs => some (List.reverseAux bs xs)
  | [], _ => rfl
  | a :: as, bs => by
      show (f a >>= fun b => List.mapM.loop f as (b :: bs)) =
        match (f a >>= fun b => List.mapM.loop f as [b]) with
        | none => none
        | some xs => some (List.reverseAux bs xs)
      cases f a with
      | none => rfl
      | some b =>
        show List.mapM.loop f as (b :: bs) =
          match List.mapM.loop f as [b] with
          | none => none
          | some xs => some (List.reverseAux bs xs)
        rw [mapM_loop_option f as (b :: bs), mapM_loop_option f as [b]]
        cases List.mapM.loop f as [] with
        | none => rfl
        | some xs => rfl

/-- The pull of a list of ports with a first port. -/
theorem pullPorts_cons {α : Type} (i : Nat) (P : List Nat) (L : List α) :
    PolyMap.pullPorts (i :: P) L =
      match nth? L i with
      | none => none
      | some x =>
          match PolyMap.pullPorts P L with
          | none => none
          | some xs => some (x :: xs) := by
  show (nth? L i >>= fun x => List.mapM.loop (fun i => nth? L i) P [x]) =
    match nth? L i with
    | none => none
    | some x =>
        match List.mapM.loop (fun i => nth? L i) P [] with
        | none => none
        | some xs => some (x :: xs)
  cases nth? L i with
  | none => rfl
  | some x => exact mapM_loop_option (fun i => nth? L i) P [x]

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
          have ih := pullPorts_gather enc hxs
          refine ⟨?_, ?_⟩
          · show enc x :: xs.map enc = nthD (L.map enc) i 0 :: gather (L.map enc) P
            rw [ih.1]
            unfold nthD
            rw [nth?_map, hx]
            rfl
          · intro j hj
            cases hj with
            | head => exact nth?_lt hx
            | tail _ hjP => exact ih.2 j hjP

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

/-- The word of the stack `outs ++ byp` at the stack index of an index of the vector
`byp ++ outs` is the word of the vector at the index. -/
theorem nthD_stackIndex (byp outs : List Nat) {i : Nat} (hi : i < byp.length + outs.length) :
    nthD (outs ++ byp) (stackIndex byp.length outs.length i) 0 = nthD (byp ++ outs) i 0 := by
  unfold stackIndex
  cases Nat.lt_or_ge i byp.length with
  | inl hb =>
    rw [if_pos hb, Nat.add_comm i outs.length, nthD_append_add, nthD_append_lt _ _ _ hb]
  | inr hle =>
    rw [if_neg (Nat.not_lt_of_ge hle)]
    have hsplit : byp.length + (i - byp.length) = i := add_sub_eq_of_le hle
    have hlt : i - byp.length < outs.length :=
      Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq hsplit) hi)
    rw [nthD_append_lt _ _ _ hlt]
    exact (nthD_append_add byp outs (i - byp.length) 0).symm.trans
      (congrArg (fun k => nthD (byp ++ outs) k 0) hsplit)

/-- The words of the vector `bypass ++ outs` at a list of indices are the words of the stack
`outs ++ bypass` at the stack indices. -/
theorem gather_stackIndex (byp outs : List Nat) {P : List Nat}
    (hP : ∀ i ∈ P, i < byp.length + outs.length) :
    gather (outs ++ byp) (P.map (stackIndex byp.length outs.length)) = gather (byp ++ outs) P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    show nthD (outs ++ byp) (stackIndex byp.length outs.length i) 0 ::
        gather (outs ++ byp) (P.map (stackIndex byp.length outs.length)) =
      nthD (byp ++ outs) i 0 :: gather (byp ++ outs) P
    rw [nthD_stackIndex byp outs (hP i (List.Mem.head _)),
      ih (fun j hj => hP j (List.Mem.tail _ hj))]

/-! ### The equations of the lowering -/

section Equations

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The parts of the code of the cases of a list at one case: the code before the case, the
code of the case, and the code after it. -/
def concatCases_nth {α : Type} {f : Nat → α → Option (List (Point evmTarget EvmLabel))} :
    ∀ {m₀ : Nat} {xs : List α} {cs : List (Point evmTarget EvmLabel)},
      concatCases f m₀ xs = some cs → ∀ {j : Nat} {x : α}, nth? xs j = some x →
        (X : List (Point evmTarget EvmLabel)) ×' (c : List (Point evmTarget EvmLabel)) ×'
          (Y : List (Point evmTarget EvmLabel)) ×' (cs = X ++ c ++ Y ∧ f (m₀ + j) x = some c)
  | _, [], _, _, _, _, hx => False.elim (by cases hx)
  | m₀, y :: xs, cs, h, j, x, hx =>
      match hc : f m₀ y with
      | none => False.elim (by rw [concatCases, hc] at h; cases h)
      | some c =>
        match hcs : concatCases f (m₀ + 1) xs with
        | none => False.elim (by rw [concatCases, hc, hcs] at h; cases h)
        | some cs' =>
          match j, hx with
          | 0, hx =>
            ⟨[], c, cs', by
              rw [concatCases, hc, hcs] at h
              cases h
              cases hx
              exact ⟨rfl, hc⟩⟩
          | j + 1, hx =>
            match concatCases_nth hcs (j := j) hx with
            | ⟨X, c', Y, hpart⟩ =>
              ⟨c ++ X, c', Y, by
                rw [concatCases, hc, hcs] at h
                cases h
                have hj : m₀ + 1 + j = m₀ + (j + 1) := Nat.succ_add m₀ j
                refine ⟨?_, ?_⟩
                · rw [hpart.1, list_append_assoc, list_append_assoc, list_append_assoc]
                · rw [← hj]
                  exact hpart.2⟩

/-- The route at an index of a list of routes with code at the index: the code at the index is
the code of the route. -/
def transferAt_eq_some {w : WiringDiagram S} {b q nStk : Nat} {routes : List (Option WireRoute)}
    {idx : Nat} {tc : List (Point evmTarget EvmLabel)}
    (h : transferAt w b q nStk routes idx = some tc) :
    (r : WireRoute) ×' (nth? routes idx = some (some r) ∧ transfer w b q nStk r = some tc) :=
  match hr : nth? routes idx with
  | none => False.elim (by unfold transferAt at h; rw [hr] at h; cases h)
  | some none => False.elim (by unfold transferAt at h; rw [hr] at h; cases h)
  | some (some r) => ⟨r, by
      unfold transferAt at h
      rw [hr] at h
      exact ⟨rfl, h⟩⟩

/-- The parts of the code of a route: the landing of its destination, the shuffle or spill
shuffle, and the jump of the landing, split constructively on `diagramSpillSlots w = 0`. -/
def transfer_eq_some {w : WiringDiagram S} {b q nStk : Nat} {r : WireRoute}
    {tc : List (Point evmTarget EvmLabel)} (h : transfer w b q nStk r = some tc) :
    (lg : Landing) ×' (sc : List Opcode) ×' (jc : List (Point evmTarget EvmLabel)) ×'
      (landing w r.dest = some lg ∧ r.portSrc.length = lg.bypass + lg.ins ∧
        lg.jump = some jc ∧ tc = plainPoints sc ++ jc ∧
        (if diagramSpillSlots w = 0 then
          nStk = b + q ∧ lg.stkSize = lg.bypass + lg.ins ∧
            b + q + r.portSrc.length + 2 ≤ 1024 ∧
            shuffle (b + q) ((lg.order r.portSrc).map (stackIndex b q)) = some sc
        else
          nStk ≤ b + q ∧ lg.stkSize ≤ lg.bypass + lg.ins ∧ lg.stkSize + 2 ≤ 1024 ∧
            spillShuffle (diagramSpillSlots w) nStk (b + q - nStk)
              (((lg.order r.portSrc).map (stackIndex b q)).take lg.stkSize)
              (((lg.order r.portSrc).map (stackIndex b q)).drop lg.stkSize) = some sc)) :=
  match hlg : landing w r.dest with
  | none => False.elim (by unfold transfer at h; rw [hlg] at h; cases h)
  | some lg =>
    match (inferInstance : Decidable (diagramSpillSlots w = 0)) with
    | isTrue h0 =>
      match hsh : shuffle (b + q) ((lg.order r.portSrc).map (stackIndex b q)) with
      | none => False.elim (by
          unfold transfer at h
          dsimp only at h
          rw [hlg] at h
          dsimp only at h
          rw [if_pos h0] at h
          have hthen := (of_ite_none_eq_some h).2
          rw [hsh] at hthen
          cases hthen)
      | some sc =>
        match hj : lg.jump with
        | none => False.elim (by
            unfold transfer at h
            dsimp only at h
            rw [hlg] at h
            dsimp only at h
            rw [if_pos h0] at h
            have hthen := (of_ite_none_eq_some h).2
            rw [hsh, hj] at hthen
            cases hthen)
        | some jc => ⟨lg, sc, jc, by
            unfold transfer at h
            dsimp only at h
            rw [hlg] at h
            dsimp only at h
            rw [if_pos h0] at h
            have hcond := of_ite_none_eq_some h
            have hthen := hcond.2
            rw [hsh, hj] at hthen
            cases hthen
            refine ⟨rfl, hcond.1.1, hj, rfl, ?_⟩
            rw [if_pos h0]
            exact ⟨hcond.1.2.1, hcond.1.2.2.1, hcond.1.2.2.2, hsh⟩⟩
    | isFalse hne =>
      match hsh : spillShuffle (diagramSpillSlots w) nStk (b + q - nStk)
          (((lg.order r.portSrc).map (stackIndex b q)).take lg.stkSize)
          (((lg.order r.portSrc).map (stackIndex b q)).drop lg.stkSize) with
      | none => False.elim (by
          unfold transfer at h
          dsimp only at h
          rw [hlg] at h
          dsimp only at h
          rw [if_neg hne] at h
          have hthen := (of_ite_none_eq_some h).2
          rw [hsh] at hthen
          cases hthen)
      | some sc =>
        match hj : lg.jump with
        | none => False.elim (by
            unfold transfer at h
            dsimp only at h
            rw [hlg] at h
            dsimp only at h
            rw [if_neg hne] at h
            have hthen := (of_ite_none_eq_some h).2
            rw [hsh, hj] at hthen
            cases hthen)
        | some jc => ⟨lg, sc, jc, by
            unfold transfer at h
            dsimp only at h
            rw [hlg] at h
            dsimp only at h
            rw [if_neg hne] at h
            have hcond := of_ite_none_eq_some h
            have hthen := hcond.2
            rw [hsh, hj] at hthen
            cases hthen
            refine ⟨rfl, hcond.1.1, hj, rfl, ?_⟩
            rw [if_neg hne]
            exact ⟨hcond.1.2.1, hcond.1.2.2.1, hcond.1.2.2.2, hsh⟩⟩

/-- The part of the code of an operation box with one bypass case after its label and the code
of the operation: the code of its route. -/
def opBoxCode_eq_some {ops : OpCode S} {w : WiringDiagram S} {i : Nat} {o : S.Op}
    {B : List Ty} {routes : List (Option WireRoute)} {c : List (Point evmTarget EvmLabel)}
    (h : opBoxCode ops w i o B routes = some c) :
    let K := diagramSpillSlots w
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    let stkB := bypassOnStack K (maxNat a q) B.length
    (tc : List (Point evmTarget EvmLabel)) ×'
      (((K = 0 ∨ maxNat a q ≤ 12) ∧ a + ops.extra o + stkB ≤ 1024) ∧
        transferAt w B.length q (q + stkB) routes
          (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
        c = .label (boxLabel i 0 (a + stkB)) ::
          (ops.code o (Entry.words stkB) (.inner i) ++ tc)) :=
  let K := diagramSpillSlots w
  let a := (S.inVals o).length
  let q := (S.outVals o).length
  let stkB := bypassOnStack K (maxNat a q) B.length
  match htc : transferAt w B.length q (q + stkB) routes
      (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) with
  | none => False.elim (by
      unfold opBoxCode at h
      dsimp only at h
      have hthen := (of_ite_none_eq_some h).2
      rw [htc] at hthen
      cases hthen)
  | some tc => ⟨tc, by
      unfold opBoxCode at h
      dsimp only at h
      have hcond := of_ite_none_eq_some h
      have hthen := hcond.2
      rw [htc] at hthen
      cases hthen
      exact ⟨hcond.1, htc, rfl⟩⟩

/-- The part of the code after a box with shared code, for one bypass case, after its label:
the code of the route of the case. -/
def afterCase_eq_some {w : WiringDiagram S} {i : Nat} {o : S.Op} {b : Nat}
    {routes : List (Option WireRoute)} {m : Nat} {B : List Ty}
    {c : List (Point evmTarget EvmLabel)} (h : afterCase w i o b routes m B = some c) :
    let K := diagramSpillSlots w
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    let stkB := bypassOnStack K (maxNat a q + 1) b
    (tc : List (Point evmTarget EvmLabel)) ×'
      (B.length = b ∧
        transferAt w b q (q + stkB) routes
          (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some tc ∧
        c = .label (afterLabel i m (q + stkB)) :: tc) :=
  let K := diagramSpillSlots w
  let a := (S.inVals o).length
  let q := (S.outVals o).length
  let stkB := bypassOnStack K (maxNat a q + 1) b
  match htc : transferAt w b q (q + stkB) routes
      (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) with
  | none => False.elim (by
      unfold afterCase at h
      dsimp only at h
      have hthen := (of_ite_none_eq_some h).2
      rw [htc] at hthen
      cases hthen)
  | some tc => ⟨tc, by
      unfold afterCase at h
      dsimp only at h
      have hcond := of_ite_none_eq_some h
      have hthen := hcond.2
      rw [htc] at hthen
      cases hthen
      exact ⟨hcond.1, htc, rfl⟩⟩

/-- The parts of the code of an operation box with shared code after its label and the code of
the operation: the return, and the code after the box for each bypass case. -/
def sharedBoxCode_eq_some {ops : OpCode S} {w : WiringDiagram S} {i : Nat} {o : S.Op}
    {b : Nat} {cases : List (List Ty)} {routes : List (Option WireRoute)}
    {c : List (Point evmTarget EvmLabel)} (h : sharedBoxCode ops w i o b cases routes = some c) :
    let K := diagramSpillSlots w
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    let stkB := bypassOnStack K (maxNat a q + 1) b
    (rc : List (Point evmTarget EvmLabel)) ×' (ac : List (Point evmTarget EvmLabel)) ×'
      (((K = 0 ∨ maxNat a q ≤ 11) ∧ a + ops.extra o + (stkB + 1) ≤ 1024) ∧
        returnCode (afterLabels i (q + stkB) 0 cases) q = some rc ∧
        concatCases (afterCase w i o b routes) 0 cases = some ac ∧
        c = .label (sharedLabel i a (q + stkB) stkB) ::
          (ops.code o (.ret (q + stkB) :: Entry.words stkB) (.inner i) ++
            (rc ++ ac))) :=
  let K := diagramSpillSlots w
  let a := (S.inVals o).length
  let q := (S.outVals o).length
  let stkB := bypassOnStack K (maxNat a q + 1) b
  match hrc : returnCode (afterLabels i (q + stkB) 0 cases) q with
  | none => False.elim (by
      unfold sharedBoxCode at h
      dsimp only at h
      have hthen := (of_ite_none_eq_some h).2
      rw [hrc] at hthen
      cases hthen)
  | some rc =>
    match hac : concatCases (afterCase w i o b routes) 0 cases with
    | none => False.elim (by
        unfold sharedBoxCode at h
        dsimp only at h
        have hthen := (of_ite_none_eq_some h).2
        rw [hrc, hac] at hthen
        cases hthen)
    | some ac => ⟨rc, ac, by
        unfold sharedBoxCode at h
        dsimp only at h
        have hcond := of_ite_none_eq_some h
        have hthen := hcond.2
        rw [hrc, hac] at hthen
        cases hthen
        exact ⟨hcond.1, hrc, rfl, rfl⟩⟩

/-- The parts of the code of a bypass case of a branch box: the code of the route of a true
flag and the code of the route of a false flag. -/
def branchCase_eq_some {w : WiringDiagram S} {i : Nat} {boolTy : Ty}
    {routes : List (Option WireRoute)} {m : Nat} {B : List Ty}
    {c : List (Point evmTarget EvmLabel)} (h : branchCase w i boolTy routes m B = some c) :
    let stkB := bypassOnStack (diagramSpillSlots w) 1 B.length
    (tT : List (Point evmTarget EvmLabel)) ×' (tF : List (Point evmTarget EvmLabel)) ×'
      (stkB + 2 ≤ 1024 ∧
        transferAt w B.length 0 stkB routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
        transferAt w B.length 0 stkB routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
        c = .label (boxLabel i m (1 + stkB)) :: .jump .iftrue (takenLabel i m stkB) ::
          (tF ++ .label (takenLabel i m stkB) :: tT)) :=
  let stkB := bypassOnStack (diagramSpillSlots w) 1 B.length
  match htT : transferAt w B.length 0 stkB routes
      (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) with
  | none => False.elim (by
      unfold branchCase at h
      dsimp only at h
      have hthen := (of_ite_none_eq_some h).2
      rw [htT] at hthen
      cases hthen)
  | some tT =>
    match htF : transferAt w B.length 0 stkB routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) with
    | none => False.elim (by
        unfold branchCase at h
        dsimp only at h
        have hthen := (of_ite_none_eq_some h).2
        rw [htT, htF] at hthen
        cases hthen)
    | some tF => ⟨tT, tF, by
        unfold branchCase at h
        dsimp only at h
        have hcond := of_ite_none_eq_some h
        have hthen := hcond.2
        rw [htT, htF] at hthen
        cases hthen
        exact ⟨hcond.1, htT, htF, rfl⟩⟩

/-- The parts of the listing of a lowered diagram before the label of the exit: the code of the
entry route and the code of the boxes, with the checks of the listing. -/
def lowerDiagram_eq_some {ops : OpCode S} {w : WiringDiagram S}
    {l : List (Point evmTarget EvmLabel)} (h : lowerDiagram ops w = some l) :
    let K := diagramSpillSlots w
    let nIn := w.outerIn.portCount 0
    let nOut := w.outerOut.portCount 0
    (ec : List (Point evmTarget EvmLabel)) ×' (bc : List (Point evmTarget EvmLabel)) ×'
      (transferAt w 0 nIn (outerStk K nIn) w.entry 0 = some ec ∧
        concatCases (lowerBox ops w) 0 w.boxes = some bc ∧
        l = ec ++ (bc ++ [.label (exitLabel w)]) ∧
        listingOk (Entry.words (outerStk K nIn)) (Entry.words (outerStk K nOut)) l = true) :=
  let K := diagramSpillSlots w
  let nIn := w.outerIn.portCount 0
  let nOut := w.outerOut.portCount 0
  match hec : transferAt w 0 nIn (outerStk K nIn) w.entry 0 with
  | none => False.elim (by
      unfold lowerDiagram at h
      dsimp only at h
      have hthen := (of_ite_none_eq_some h).2
      rw [hec] at hthen
      cases hthen)
  | some ec =>
    match hbc : concatCases (lowerBox ops w) 0 w.boxes with
    | none => False.elim (by
        unfold lowerDiagram at h
        dsimp only at h
        have hthen := (of_ite_none_eq_some h).2
        rw [hec, hbc] at hthen
        cases hthen)
    | some bc => ⟨ec, bc, by
        unfold lowerDiagram at h
        dsimp only at h
        have hthen := (of_ite_none_eq_some h).2
        rw [hec, hbc] at hthen
        have hchecked : (match listingOk (Entry.words (outerStk K nIn))
              (Entry.words (outerStk K nOut)) (ec ++ (bc ++ [.label (exitLabel w)])) with
            | true => some (ec ++ (bc ++ [.label (exitLabel w)]))
            | false => none) = some l := hthen
        cases hok : listingOk (Entry.words (outerStk K nIn))
            (Entry.words (outerStk K nOut)) (ec ++ (bc ++ [.label (exitLabel w)])) with
        | false => rw [hok] at hchecked; cases hchecked
        | true =>
          rw [hok] at hchecked
          cases hchecked
          exact ⟨hec, rfl, rfl, hok⟩⟩

/-! ### Landings -/

/-- A list with its first element moved to its end has the length of the list. -/
private theorem length_rotateOnce_eq {α : Type} : ∀ (xs : List α), (rotateOnce xs).length = xs.length
  | [] => rfl
  | x :: t => length_append_add t [x]

/-- An element of a list with its first element moved to its end is an element of the list. -/
private theorem mem_of_mem_rotateOnce {α : Type} {a : α} : ∀ {xs : List α},
    a ∈ rotateOnce xs → a ∈ xs
  | [], h => h
  | x :: t, h => by
      cases mem_append_cases (xs := t) (ys := [x]) h with
      | inl ht => exact List.Mem.tail _ ht
      | inr hx =>
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hn => cases hn

/-- The sources in the order of a landing have the number of the sources. -/
theorem EvmLower.Landing.length_order (lg : Landing) (P : List Nat) :
    (lg.order P).length = P.length := by
  unfold Landing.order
  cases lg.ret with
  | none =>
    exact (length_append_add _ _).trans (length_drop_add_length_take lg.bypass P)
  | some _ =>
    show (rotateOnce (P.drop lg.bypass) ++ P.take lg.bypass).length = P.length
    rw [length_append_add, length_rotateOnce_eq]
    exact length_drop_add_length_take lg.bypass P

/-- Each source in the order of a landing is a source. -/
theorem EvmLower.Landing.mem_order {lg : Landing} {P : List Nat} {i : Nat}
    (h : i ∈ lg.order P) :
    i ∈ P := by
  unfold Landing.order at h
  cases hret : lg.ret with
  | none =>
    rw [hret] at h
    cases mem_append_cases h with
    | inl hd => exact mem_of_mem_drop_part hd
    | inr ht => exact List.mem_of_mem_take ht
  | some _ =>
    rw [hret] at h
    cases mem_append_cases h with
    | inl hd => exact mem_of_mem_drop_part (mem_of_mem_rotateOnce hd)
    | inr ht => exact List.mem_of_mem_take ht

/-- The label after a shared box for a bypass case is a member of `afterLabels`. -/
theorem mem_afterLabels {α : Type} (i n : Nat) : ∀ (m₀ : Nat) {xs : List α} {j : Nat}
    {x : α}, nth? xs j = some x → afterLabel i (m₀ + j) n ∈ afterLabels i n m₀ xs
  | _, [], _, _, h => nomatch h
  | _, _ :: _, 0, _, _ => List.Mem.head _
  | m₀, _ :: xs, j + 1, _, h => by
    have ih := mem_afterLabels i n (m₀ + 1) (xs := xs) h
    have heq : m₀ + 1 + j = m₀ + (j + 1) := Nat.succ_add m₀ j
    rw [heq] at ih
    exact List.Mem.tail _ ih

/-- The values of a bypass case of a branch box with a landing, and the landing of the case. -/
def boxLanding_branch {K i m : Nat} {bspec : BoxSpec S} {boolTy : Ty} {lg : Landing}
    (hkind : bspec.kind = .branch boolTy) (h : boxLanding K i m bspec = some lg) :
    (B : List Ty) ×' (nth? bspec.bypass m = some B ∧
      lg = ⟨boxLabel i m (1 + bypassOnStack K 1 B.length), B.length, 1,
        1 + bypassOnStack K 1 B.length, none⟩) :=
  match hB : nth? bspec.bypass m with
  | none => False.elim (by unfold boxLanding at h; rw [hB] at h; cases h)
  | some B => ⟨B, by
      unfold boxLanding at h
      rw [hB, hkind] at h
      cases h
      exact ⟨rfl, rfl⟩⟩

/-- The values of a bypass case of an operation box with a landing, and the landing of the
case. -/
def boxLanding_op {K i m : Nat} {bspec : BoxSpec S} {o : S.Op} {lg : Landing}
    (hkind : bspec.kind = .op o) (h : boxLanding K i m bspec = some lg) :
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    (B : List Ty) ×' (_ : nth? bspec.bypass m = some B) ×'
      (((B₀ : List Ty) ×' (bspec.bypass = [B₀] ∧
          let stkB := bypassOnStack K (maxNat a q) B₀.length
          lg = ⟨boxLabel i 0 (a + stkB), B.length, a, a + stkB, none⟩)) ⊕'
        ((B₀ : List Ty) ×' (B₁ : List Ty) ×' (Bs : List (List Ty)) ×'
          (bspec.bypass = B₀ :: B₁ :: Bs ∧
            let stkB := bypassOnStack K (maxNat a q + 1) B₀.length
            lg = ⟨sharedLabel i a (q + stkB) stkB, B.length, a, a + stkB,
              some (afterLabel i m (q + stkB))⟩))) :=
  match hB : nth? bspec.bypass m with
  | none => False.elim (by unfold boxLanding at h; rw [hB] at h; cases h)
  | some B =>
    match hbyp : bspec.bypass with
    | [] => False.elim (by rw [hbyp] at hB; cases hB)
    | [B₀] => ⟨B, rfl, .inl ⟨B₀, by
        unfold boxLanding at h
        rw [hB, hkind, hbyp] at h
        cases h
        exact ⟨rfl, rfl⟩⟩⟩
    | B₀ :: B₁ :: Bs => ⟨B, rfl, .inr ⟨B₀, B₁, Bs, by
        unfold boxLanding at h
        rw [hB, hkind, hbyp] at h
        cases h
        exact ⟨rfl, rfl⟩⟩⟩

end Equations

/-! ### The listing of a lowered diagram -/

section Checked

variable {Ty Eff : Type} {S : Signature Ty Eff} {ops : OpCode S} {w : WiringDiagram S}
  {l : List (Point evmTarget EvmLabel)}

/-- A list that passes the check `distinct` has no element two times. -/
theorem distinct_nodup {α : Type} [DecidableEq α] : ∀ {xs : List α},
    distinct xs = true → xs.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h =>
      have hx : (!(xs.contains x) && distinct xs) = true := h
      List.Pairwise.cons
        (ne_of_elem_eq_false (eq_false_of_not_eq_true (and_true_left hx)))
        (distinct_nodup (and_true_right hx))

/-- The checks of the listing of a lowered diagram. -/
theorem lowerDiagram_listingOk (h : lowerDiagram ops w = some l) :
    listingOk (Entry.words (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
      (Entry.words (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0))) l = true :=
  (lowerDiagram_eq_some h).2.2.2.2.2

/-- The listing of a lowered diagram has a type from the stack-resident input words to the
stack-resident output words. -/
theorem lowerDiagram_wellShaped (h : lowerDiagram ops w = some l) :
    wellShaped Prod.snd (Entry.words (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
      (Entry.words (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0))) l = true :=
  and_true_left (and_true_left (and_true_left (and_true_left (and_true_left
    (lowerDiagram_listingOk h)))))

/-- The listing of a lowered diagram binds no key two times. -/
theorem lowerDiagram_keys_nodup (h : lowerDiagram ops w = some l) :
    ((binders l).map Prod.fst).Nodup :=
  distinct_nodup (and_true_right (and_true_left (and_true_left (and_true_left
    (and_true_left (lowerDiagram_listingOk h))))))

/-- The listing of a lowered diagram binds no label two times. -/
theorem lowerDiagram_binders_nodup (h : lowerDiagram ops w = some l) : (binders l).Nodup :=
  nodup_of_nodup_map Prod.fst (lowerDiagram_keys_nodup h)

/-- Equality of EVM labels from Boolean equality. -/
private theorem eq_of_beq_evmLabel {a b : EvmLabel} (h : (a == b) = true) : a = b :=
  eq_of_beq_prod (fun h => of_decide_eq_true h)
    (eq_of_beq_list (fun h => of_decide_eq_true h)) h

/-- The listing of a lowered diagram binds each label that it has a reference to. -/
theorem lowerDiagram_references (h : lowerDiagram ops w = some l) :
    ∀ ℓ ∈ references l, ℓ ∈ binders l := fun _ hℓ =>
  mem_of_contains_by eq_of_beq_evmLabel
    (all_of_mem (p := fun ℓ => (binders l).contains ℓ)
      (and_true_right (and_true_left (and_true_left (and_true_left (lowerDiagram_listingOk h)))))
      hℓ)

/-- A listing that passes the check `returnsDistinct` has each reference of a return point one
time. -/
theorem returnsDistinct_nodup : ∀ {l : List (Point evmTarget EvmLabel)},
    returnsDistinct l = true →
      ∀ (p : evmTarget.Plain) (ℓs : List EvmLabel), Point.ret p ℓs ∈ l → ℓs.Nodup
  | [], _, _, _, h => nomatch h
  | .plain _ :: l, hd, p, ℓs, h => by
      cases h with
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd p ℓs h'
  | .jump _ _ :: l, hd, p, ℓs, h => by
      cases h with
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd p ℓs h'
  | .label _ :: l, hd, p, ℓs, h => by
      cases h with
      | tail _ h' => exact returnsDistinct_nodup (l := l) hd p ℓs h'
  | .ret _ ℓs' :: l, hd, p, ℓs, h => by
      have hand : (distinct ℓs' && returnsDistinct l) = true := hd
      cases h with
      | head => exact distinct_nodup (and_true_left hand)
      | tail _ h' => exact returnsDistinct_nodup (l := l) (and_true_right hand) p ℓs h'

/-- Each return point of the listing of a lowered diagram has each of its references one
time. -/
theorem lowerDiagram_returns_nodup (h : lowerDiagram ops w = some l) :
    ∀ (p : evmTarget.Plain) (ℓs : List EvmLabel), Point.ret p ℓs ∈ l → ℓs.Nodup :=
  returnsDistinct_nodup (and_true_right (and_true_left (and_true_left (lowerDiagram_listingOk h))))

/-- The listing of a lowered diagram has a typed form from the stack-resident input words to the
stack-resident output words, and the interface of the typed form has no import. -/
theorem lowerDiagram_typedForm (h : lowerDiagram ops w = some l) :
    ∃ (K : Intf EvmLabel)
      (b : Bytecode evmTarget Prod.snd
        (Entry.words (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
        (Entry.words (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0))) K),
      Bytecode.ofListing Prod.snd
        (Entry.words (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
        (Entry.words (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0))) l = some ⟨K, b⟩ ∧
      K.imp = [] :=
  Bytecode.ofListing_closed_of_wellShaped (lowerDiagram_wellShaped h)
    (lowerDiagram_binders_nodup h) (lowerDiagram_returns_nodup h) (lowerDiagram_references h)

/-- The listing of a lowered diagram binds no key of the code around a diagram. -/
theorem lowerDiagram_binders_inner (h : lowerDiagram ops w = some l) :
    ∀ ℓ ∈ binders l, ℓ.1.isOuter = false := fun _ hℓ =>
  have hok : (binders l).all (fun ℓ => !ℓ.1.isOuter) = true :=
    and_true_right (and_true_left (lowerDiagram_listingOk h))
  eq_false_of_not_eq_true (all_of_mem (p := fun ℓ : EvmLabel => !ℓ.1.isOuter) hok hℓ)

/-- The size of the listing of a lowered diagram is below `2 ^ 16`. -/
theorem lowerDiagram_size (h : lowerDiagram ops w = some l) : listingSize l < 2 ^ 16 :=
  of_decide_eq_true (and_true_right (lowerDiagram_listingOk h))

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
  have hparts := nodup_append_parts hnodup
  have hne : ∀ a ∈ binders pre ++ binders post, ∀ b ∈ binders l, a ≠ b := by
    intro a ha b hb hab
    have h₁ := houter a ha
    rw [hab, hinner b hb] at h₁
    cases h₁
  rw [binders_append, binders_append]
  refine nodup_append_of_parts (nodup_append_of_parts hparts.1 hl ?_) hparts.2.1 ?_
  · exact fun a ha b hb => hne a (List.mem_append_left _ ha) b hb
  · intro a ha b hb
    cases mem_append_cases ha with
    | inl ha' => exact hparts.2.2 a ha' b hb
    | inr ha' => exact fun hab => hne b (List.mem_append_right _ hb) a ha' hab.symm

end Checked

end Sonatina
