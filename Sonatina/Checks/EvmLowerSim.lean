import Sonatina.EvmOpCodeSound
import Sonatina.KernelCompare

/-!
# Checks of the constructive lowering equations, stack runs, and forward simulation

Kernel-checked witness elimination and `#print axioms` guards for `ListNat`,
`BytecodePositions`, `EvmStackRun`, `EvmLowerEquations`, `EvmPositions`, and `EvmLowerSound`:

1. Symbolic `.refl` laws for `Bytecode.Goes`, `State.set_eq_self`, `OpSem.stepOutcome_ok`,
   `sound_binary`, `BoxesAt`, `Landing.jump_goes`, `PointsAt.goes_sharedJump`,
   `BoxesAt.transfer_sim`, and `stepView`.
2. Stack shuffle witness elimination (`StackRun.length`) on symbolic stack words for 2-word,
   8-word, and 16-word shuffles.
3. Lowering equation data witnesses (`lowerDiagram_eq_some`, `concatCases_nth`,
   `transferAt_eq_some`, `transfer_eq_some`, `boxLanding_branch`, `boxLanding_op`) on `sumLoop`.
4. Forward simulation (`BoxesAt.stepSim`, `lowerDiagram_loop`, `lowerDiagram_run`) in the
   kernel on `oneAddDiagram` (full `Fragment.chain` / `Chain.toChain` elimination via
   `chainSteps`) and `sharedBranchDiagram` (branch + shuffles + `Para_×` shared-code `ADD`),
   with negative `#guard_msgs` checks confirming kernel rejection of wrong step counts and
   output stacks.
5. Zero-axiom `#guard_msgs in #print axioms` guards across all six modules.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmLowerSim

open EvmLower Prelude ListNat
open scoped Prelude
open WiringDiagram (End)

/-! ### 1. Symbolic `.refl` checks -/

section SymbolicChecks

section GoesLaws

variable {L St E : Type} {T : Target} {stackOf : L → List T.Entry}
  {addr : L → Nat} {sem : T.Semantics St E} {ψ₁ ψ₂ : List T.Entry} {K : Intf L}
  {b : Bytecode T stackOf ψ₁ ψ₂ K} {o o' o'' : Fragment.Out St E K (Chain.Pos b)}
  {m : Chain.Pos b × St} {r : Response St E K}

example (g : Bytecode.Goes addr sem b o o') : Bytecode.Goes.trans (Bytecode.Goes.refl o) g ≡ g :=
  .refl

example (e : Chain.step (fun c => Code.response addr sem c) b m ≡ o')
    (g : Bytecode.Goes addr sem b o' o'') :
    Bytecode.Goes.trans (Bytecode.Goes.single e) g ≡ Steps.cons (Identity.cong Sum.inr e) g :=
  .refl

example : Bytecode.Goes.loop (Bytecode.Goes.refl (addr := addr) (sem := sem) (b := b) (.inl r)) ≡
    Loop.exit .refl :=
  .refl

example (e : Chain.step (fun c => Code.response addr sem c) b m ≡ o')
    (g : Bytecode.Goes addr sem b o' (.inl r)) :
    Bytecode.Goes.loop (Bytecode.Goes.trans (Bytecode.Goes.single e) g) ≡
      Loop.next (Identity.cong Sum.inr e) (Bytecode.Goes.loop g) :=
  .refl

end GoesLaws

section PositionsLaws

variable {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}
  {addr : EvmLabel → Nat} {cd : CallData} {mh h : Heap Nat Nat} {r : EvmRes}
  {before f : List (Point evmTarget EvmLabel)} {L : Layout} {F : Heap Nat Nat → Type}
  {s : State EvmPart}

example : State.set_eq_self s (.slot 3) (.slot 3) ≡ .refl := .refl

example : State.set_eq_self s (.slot 3) (.array 0 4) ≡ .refl := .refl

example {st : List Nat} (hP : PointsAt b.listing before (plainPoints [] ++ f)) :
    hP.goes_stackRun (addr := addr) (r := r) (StackRun.nil (cd := cd) st) ≡
      Bytecode.Goes.refl _ :=
  .refl

example :
    OpSem.stepOutcome_ok (sem := evmOpSem 0) (o := EvmOp.add) (args := [word 1, word 2])
        (s := s) (outs := [word 3]) (s' := s) .refl ≡ ⟨[], .refl, .refl⟩ :=
  .refl

example (closed : K.imp = []) (hn : (binders b.listing).Nodup) {ψ : List Entry}
    {key : Nat → BlockKey} (hP : PointsAt b.listing before (evmOpCode.code EvmOp.add ψ key))
    (hrel : L.Framed F s h)
    (hdepth : [word 1, word 2].length + evmOpCode.extra EvmOp.add + ([] : List Nat).length ≤
      1024) :
    ((sound_binary (cd := cd) (L := L) (F := F) (o := EvmOp.add) (op := Opcode.add)
        (f := fun a b => wrap256 (a + b)) rfl rfl .refl rfl .refl (fun _ _ _ => .refl)
        rfl).ok (addr := addr) (args := [word 1, word 2]) (outs := [word 3]) (s' := s)
        (rest := []) (mh := mh) closed hn hP .refl hrel hdepth).2.1 ≡ h :=
  .refl

example (closed : K.imp = []) (hn : (binders b.listing).Nodup) {ψ : List Entry}
    {key : Nat → BlockKey} (hP : PointsAt b.listing before (evmOpCode.code EvmOp.add ψ key))
    (hrel : L.Framed F s h)
    (hdepth : [word 1, word 2].length + evmOpCode.extra EvmOp.add + ([] : List Nat).length ≤
      1024) :
    ((sound_binary (cd := cd) (L := L) (F := F) (o := EvmOp.add) (op := Opcode.add)
        (f := fun a b => wrap256 (a + b)) rfl rfl .refl rfl .refl (fun _ _ _ => .refl)
        rfl).ok (addr := addr) (args := [word 1, word 2]) (outs := [word 3]) (s' := s)
        (rest := []) (mh := mh) closed hn hP .refl hrel hdepth).2.2.2.1 ≡ hrel :=
  .refl

example (closed : K.imp = []) (hn : (binders b.listing).Nodup) {ψ : List Entry}
    {key : Nat → BlockKey} (hP : PointsAt b.listing [] (evmOpCode.code EvmOp.add ψ key))
    (hrel : L.Framed F s h)
    (hdepth : [word 1, word 2].length + evmOpCode.extra EvmOp.add + ([] : List Nat).length ≤
      1024) :
    ((sound_binary (cd := cd) (L := L) (F := F) (o := EvmOp.add) (op := Opcode.add)
        (f := fun a b => wrap256 (a + b)) rfl rfl .refl rfl .refl (fun _ _ _ => .refl)
        rfl).ok (addr := addr) (args := [word 1, word 2]) (outs := [word 3]) (s' := s)
        (rest := []) (mh := mh) closed hn hP .refl hrel hdepth).2.2.2.2 ≡
      Bytecode.Goes.trans (Bytecode.goes_plain hP.head .refl) (Bytecode.Goes.refl _) :=
  .refl

end PositionsLaws

section RouteAndStepLaws

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {ψ₁ ψ₂ : List Entry}
  {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {mh h : Heap Nat Nat}
  {r : EvmRes}

example (ctx : BoxesAt ops w addr b) :
    (ctx.landing_split (d := .exit 0)
      (lg := ⟨exitLabel w, 0, w.outerOut.portCount 0,
        outerStk (diagramSpillSlots w) (w.outerOut.portCount 0), none⟩) rfl).1 ≡ ctx.exit.1 :=
  .refl

example (closed : K.imp = []) (hn : (binders b.listing).Nodup) {label : EvmLabel}
    {bypass ins stkSize : Nat} {before a : List (Point evmTarget EvmLabel)}
    (hP : PointsAt b.listing before [Point.jump EvmJump.goto label])
    (hℓ : ∃ c, b.listing = a ++ .label label :: c) {vals : List (Tagged Val)}
    (hlen : vals.length = bypass + ins) (hstkLe : stkSize ≤ bypass + ins)
    (hb : stkSize + 2 ≤ 1024)
    (hb' : (((vals.drop bypass ++ vals.take bypass).map enc).take stkSize).length + 1 ≤ 1024) :
    Landing.jump_goes (enc := enc) (addr := addr) (cd := cd) (r := r)
        (lg := ⟨label, bypass, ins, stkSize, none⟩) closed hn rfl hP hℓ (fun _ hr => nomatch hr)
        hlen hstkLe (fun _ hr => nomatch hr) hb ≡
      hP.goes_goto closed hn hℓ hb' :=
  .refl

example (closed : K.imp = []) (hn : (binders b.listing).Nodup) {ℓ label : EvmLabel}
    {a : List (Point evmTarget EvmLabel)} {x : Nat} {Y : List Nat} (hlt : 0 < 16)
    (hP : PointsAt b.listing []
      [Point.jump EvmJump.pushLabel ℓ, Point.plain (Opcode.swap ⟨0, hlt⟩),
        Point.jump EvmJump.goto label])
    (hℓ : ∃ c, b.listing = a ++ .label label :: c) (ha : addr ℓ < 2 ^ 16)
    (hb : ([x] ++ Y).length + 2 ≤ 1024) (hb₁ : (x :: Y).length + 1 ≤ 1024)
    (hb₂ : (x :: addr ℓ :: Y).length ≤ 1024) (hb₃ : (x :: addr ℓ :: Y).length + 1 ≤ 1024)
    (hx : exchange (addr ℓ :: x :: Y) 0 = some (x :: addr ℓ :: Y)) :
    PointsAt.goes_sharedJump (cd := cd) (r := r) (X := [x])
        (sw := [Opcode.swap ⟨0, hlt⟩]) hP closed hn rfl hℓ ha hb ≡
      (hP.goes_pushLabel ha hb₁).trans
        ((hP.tail.goes_swap ⟨0, hlt⟩ hx hb₂).trans (hP.tail.tail.goes_goto closed hn hℓ hb₃)) :=
  .refl

example {t : Ty} (ctx : BoxesAt ops ⟨[[t]], [[t]], [], [], []⟩ addr b)
    {tc : List (Point evmTarget EvmLabel)}
    (ht : transfer (⟨[[t]], [[t]], [], [], []⟩ : WiringDiagram S) 0 1 1 ⟨.exit 0, [0]⟩ = some tc)
    (hP : PointsAt b.listing [] tc)
    {v : Tagged Val} {s : State Part} (hrel : Rel s h) :
    (ctx.transfer_sim (enc := enc) (cd := cd) (MemF := fun m => m ≡ mh) (mh := mh)
        (spill := []) (byp := []) (outs := [v]) (d := .exit 0) (vals := [v])
        ht hP rfl rfl rfl rfl .refl (emptySpillStar mh) hrel).1 ≡
      Chain.start b (ctx.exit.1.length + 1)
        (landingStack enc addr ⟨exitLabel (⟨[[t]], [[t]], [], [], []⟩ : WiringDiagram S), 0, 1, 1, none⟩ [v],
          (mh, h)) :=
  .refl

example {l : List (Point evmTarget EvmLabel)} (hl : lowerDiagram ops w = some l)
    (hb : b.listing = l) (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    (boxesAt_of_listing (addr := addr) hl hb closed hbound hinj).exit.1 ≡
      (lowerDiagram_eq_some hl).1 ++ (lowerDiagram_eq_some hl).2.1 :=
  .refl

example (k : Nat) (vals : List (Tagged Val)) (s : State Part) :
    stepView (sem := sem) (asBool := asBool) (w := w) ⟨.exit k, vals, s⟩ .refl ≡
      .exit k vals s .refl .refl :=
  .refl

end RouteAndStepLaws

end SymbolicChecks

/-! ### 2. Stack shuffle kernel checks on symbolic words -/

section StackShuffleChecks

private def exchangeTopCode : List Opcode :=
  [.swap ⟨0, by decide⟩]

private theorem shuffle_exchangeTop : shuffle 2 [1, 0] = some exchangeTopCode :=
  rfl

private theorem bound_of_rest {rest : List Nat} (hr : rest.length ≤ 1000) (k : Nat)
    (hk : k + 1000 ≤ 1024) : k + rest.length ≤ 1024 :=
  Nat.le_trans (Nat.add_le_add_left hr k) hk

def exchangeTopRun (cd : CallData) (a b : Nat) (rest : List Nat)
    (hr : rest.length ≤ 1000) :
    StackRun cd exchangeTopCode ([a, b] ++ rest) (gather [a, b] [1, 0] ++ rest) :=
  shuffle_stackRun shuffle_exchangeTop rfl (bound_of_rest hr 4 (by decide))

def keepTopRun (cd : CallData) (a b : Nat) (rest : List Nat)
    (hr : rest.length ≤ 1000) :
    StackRun cd [] ([a, b] ++ rest) (gather [a, b] [0, 1] ++ rest) :=
  shuffle_stackRun (n := 2) (srcs := [0, 1]) rfl rfl (bound_of_rest hr 4 (by decide))

def dropTopRun (cd : CallData) (a b : Nat) (rest : List Nat)
    (hr : rest.length ≤ 1000) :
    StackRun cd [.pop, .pop] ([a, b] ++ rest) (gather [a, b] [] ++ rest) :=
  shuffle_stackRun (n := 2) (srcs := []) rfl rfl (bound_of_rest hr 2 (by decide))

private def spreadCode : List Opcode :=
  (shuffle 8 [7, 2, 2, 0, 1, 3, 3, 6, 5, 4, 0, 7]).getD []

private theorem shuffle_spread : shuffle 8 [7, 2, 2, 0, 1, 3, 3, 6, 5, 4, 0, 7] = some spreadCode := by
  kernel_rfl

def spreadRun (cd : CallData) (a b c d e f g k : Nat) (rest : List Nat)
    (hr : rest.length ≤ 1000) :
    StackRun cd spreadCode ([a, b, c, d, e, f, g, k] ++ rest)
      (gather [a, b, c, d, e, f, g, k] [7, 2, 2, 0, 1, 3, 3, 6, 5, 4, 0, 7] ++ rest) :=
  shuffle_stackRun shuffle_spread rfl (bound_of_rest hr 20 (by decide))

private def rev16Srcs : List Nat :=
  [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

private def rev16Code : List Opcode :=
  (shuffle 16 rev16Srcs).getD []

private theorem shuffle_rev16 : shuffle 16 rev16Srcs = some rev16Code := by
  kernel_rfl

def rev16Run (cd : CallData)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat)
    (rest : List Nat) (hr : rest.length ≤ 992) :
    StackRun cd rev16Code
      ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] ++ rest)
      (gather [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] rev16Srcs ++
        rest) :=
  shuffle_stackRun shuffle_rev16 rfl (Nat.le_trans (Nat.add_le_add_left hr 32) (by decide))

private def dropDup16Srcs : List Nat :=
  [0, 15, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def dropDup16Code : List Opcode :=
  (shuffle 16 dropDup16Srcs).getD []

private theorem shuffle_dropDup16 : shuffle 16 dropDup16Srcs = some dropDup16Code := by
  kernel_rfl

def dropDup16Run (cd : CallData)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat)
    (rest : List Nat) (hr : rest.length ≤ 992) :
    StackRun cd dropDup16Code
      ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] ++ rest)
      (gather [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]
        dropDup16Srcs ++ rest) :=
  shuffle_stackRun shuffle_dropDup16 rfl (Nat.le_trans (Nat.add_le_add_left hr 32) (by decide))

section StackShuffleExamples

variable (cd : CallData) (a b c d e f g k : Nat) (rest : List Nat)
  (hr : rest.length ≤ 1000)

set_option smartUnfolding false in
example : (exchangeTopRun cd a b rest hr).length ≡ 1 := by kernel_rfl

set_option smartUnfolding false in
example : (keepTopRun cd a b rest hr).length ≡ 0 := by kernel_rfl

set_option smartUnfolding false in
example : (dropTopRun cd a b rest hr).length ≡ 2 := by kernel_rfl

set_option smartUnfolding false in
example :
    exchangeTopRun cd a b [] (Nat.zero_le _) ≡
      .cons (st' := [b, a]) .refl .refl (.nil _) := by
  kernel_rfl

set_option smartUnfolding false in
example : (spreadRun cd a b c d e f g k rest hr).length ≡ 11 := by kernel_rfl

set_option smartUnfolding false in
example (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat)
    (rest : List Nat) (hr : rest.length ≤ 992) :
    (rev16Run cd w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hr).length ≡
      22 := by
  kernel_rfl

set_option smartUnfolding false in
example (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat)
    (rest : List Nat) (hr : rest.length ≤ 992) :
    (dropDup16Run cd w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hr).length ≡
      4 := by
  kernel_rfl

example : peakSym rev16Code 16 = 16 := by decide +kernel
example : peakSym dropDup16Code 16 = 16 := by decide +kernel

end StackShuffleExamples

end StackShuffleChecks

/-! ### 3. Lowering equations on `sumLoop` -/

private def sumLoop : WiringDiagram evmSig :=
  { outerIn := [[.word]], outerOut := [[.word]]
    boxes := [ { kind := .op (.const 0), bypass := [[.word]] }
             , { kind := .branch .word, bypass := [[.word, .word]] }
             , { kind := .op .add, bypass := [[.word]] }
             , { kind := .op (.const 1), bypass := [[.word, .word]] }
             , { kind := .op .sub, bypass := [[.word]] } ]
    entry := [some ⟨.box 0 0 0, [0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0, 1, 0]⟩]
                , [some ⟨.box 2 0 0, [0, 1, 0]⟩, some ⟨.exit 0, [1]⟩]
                , [some ⟨.box 3 0 0, [0, 1]⟩]
                , [some ⟨.box 4 0 0, [1, 0, 2]⟩]
                , [some ⟨.box 1 0 0, [1, 0, 1]⟩] ] }

private theorem slLowers : (lowerDiagram evmOpCode sumLoop).isSome = true := by decide +kernel
private def slListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode sumLoop).get slLowers
private theorem slLowered : lowerDiagram evmOpCode sumLoop = some slListing :=
  Option.eq_some_of_isSome slLowers

private def slEntryCode : List (Point evmTarget EvmLabel) := (lowerDiagram_eq_some slLowered).1
private def slBoxesCode : List (Point evmTarget EvmLabel) := (lowerDiagram_eq_some slLowered).2.1
private def slBranchBox : BoxSpec evmSig := { kind := .branch .word, bypass := [[.word, .word]] }
private def slBranchParts :=
  concatCases_nth (lowerDiagram_eq_some slLowered).2.2.2.1 (j := 1) (x := slBranchBox) rfl
private def slEntryRoute : WireRoute := (transferAt_eq_some (lowerDiagram_eq_some slLowered).2.2.1).1
private def slEntryParts :=
  transfer_eq_some (transferAt_eq_some (lowerDiagram_eq_some slLowered).2.2.1).2.2

example : slListing.length = 27 := by decide +kernel
example : slListing = slEntryCode ++ (slBoxesCode ++ [.label (exitLabel sumLoop)]) := by kernel_rfl
example : slBoxesCode = slBranchParts.1 ++ slBranchParts.2.1 ++ slBranchParts.2.2.1 := by kernel_rfl
example : slEntryRoute = ⟨.box 0 0 0, [0]⟩ := by kernel_rfl
example : slEntryParts.1 = ⟨boxLabel 0 0 1, 1, 0, 1, none⟩ := by kernel_rfl
example : slEntryCode = plainPoints slEntryParts.2.1 ++ slEntryParts.2.2.1 := by kernel_rfl

/-! ### 4. Forward simulation kernel checks (`oneAddDiagram` & `sharedBranchDiagram`) -/

private def emptyLayout : Layout := ⟨[], []⟩

private def emptyState : State EvmPart
  | .slot _ => 0
  | .array _ _ => fun _ => 0
  | .exit => ()

private def emptyHolds : Layout.Holds emptyLayout emptyState PRSA.unit :=
  { left := PRSA.unit
    right := PRSA.unit
    sep := PRSA.idLeft PRSA.unit
    px := fun _ => .refl
    qx := fun _ => .refl }

private def emptyFramed : emptyLayout.Framed (fun h => h ≡ PRSA.unit) emptyState PRSA.unit :=
  { left := PRSA.unit
    right := PRSA.unit
    sep := PRSA.idLeft PRSA.unit
    px := emptyHolds
    qx := .refl }

private def zeroCD : CallData := ⟨0, 0, fun _ => 0⟩

/-- Eliminates a `Fragment.chain` witness by counting every atomic code-point step executed. -/
private def chainSteps {I : Type} {R : I → I → Intf EvmLabel → Type}
    {pd : {i j : I} → {K : Intf EvmLabel} → R i j K → Fragment EvmState EvmStop K} :
    {i k : I} → {K : Intf EvmLabel} → (b : IStar R i k K) →
      {a : K.Entry × EvmState} → {r : Response EvmState EvmStop K} →
      Fragment.chain pd b a r → Nat
  | _, _, _, .nil _, _, _, _ => 0
  | _, _, _, .cons _ _ b, _, _, run =>
    Loop.elim (R := fun _ _ => Nat)
      (fun m _ step =>
        match m, step with
        | (.inl _, _), ⟨.inl _, _, _⟩ => 1
        | (.inr _, _), ⟨.inr _, sub, _⟩ => chainSteps b sub
        | (.inl _, _), ⟨.inr _, e, _⟩ => e.elim
        | (.inr _, _), ⟨.inl _, e, _⟩ => e.elim)
      (fun m _ _ step rest =>
        match m, step with
        | (.inl _, _), ⟨.inl _, _, _⟩ => 1 + rest
        | (.inr _, _), ⟨.inr _, sub, _⟩ => chainSteps b sub + rest
        | (.inl _, _), ⟨.inr _, e, _⟩ => e.elim
        | (.inr _, _), ⟨.inl _, e, _⟩ => e.elim)
      run

/-- Extracts the exit code, output stack, and framed heap value at key `0` from `Ends`. -/
private def checkEnds {w : WiringDiagram evmSig} {K : Intf EvmLabel} {e : End EvmVal EvmPart}
    {y : Response EvmState EvmStop K}
    (ends : Ends w wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit)) (fun h => h ≡ PRSA.unit) e y) :
    Option (Nat × List Nat × Option Nat) :=
  match e, ends with
  | .inl _, _ => none
  | .inr out, ⟨_, _, _, _, _, _, _, _, _, framed⟩ => some (out.1, out.2.1.map wordOf, framed.right 0)

/-! #### Single-box framed `ADD`: full `Fragment.chain` (`Chain.toChain`) elimination -/

private def oneAddDiagram : WiringDiagram evmSig :=
  { outerIn := [[.word, .word]]
    outerOut := [[.word]]
    boxes := [{ kind := .op .add, bypass := [[]] }]
    entry := [some ⟨.box 0 0 0, [0, 1]⟩]
    afterBox := [[some ⟨.exit 0, [0]⟩]] }

private theorem oaLowers : (lowerDiagram evmOpCode oneAddDiagram).isSome = true := by decide +kernel
private def oaListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode oneAddDiagram).get oaLowers
private theorem oaLowered : lowerDiagram evmOpCode oneAddDiagram = some oaListing :=
  Option.eq_some_of_isSome oaLowers
private theorem oaTypedSome :
    (Bytecode.ofListing Prod.snd (Entry.words 2) (Entry.words 1) oaListing).isSome = true := by
  decide +kernel
@[irreducible] private def oaTyped : (K : Intf EvmLabel) ×
    Bytecode evmTarget Prod.snd (Entry.words 2) (Entry.words 1) K :=
  (Bytecode.ofListing Prod.snd (Entry.words 2) (Entry.words 1) oaListing).get oaTypedSome
@[irreducible] private def oaCode :
    Bytecode evmTarget Prod.snd (Entry.words 2) (Entry.words 1) oaTyped.1 := oaTyped.2
private theorem oaClosed : oaTyped.1.imp = [] := by decide +kernel
private theorem oaListingEq : oaCode.listing = oaListing := by kernel_rfl
private def oaAddr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 oaListing
private theorem oaBound : ∀ ℓ ∈ binders oaListing, oaAddr ℓ < 2 ^ 16 := by decide +kernel
private theorem oaInj :
    ∀ ℓ ∈ binders oaListing, ∀ ℓ' ∈ binders oaListing, oaAddr ℓ' = oaAddr ℓ → ℓ' = ℓ := by
  decide +kernel
private theorem oaCovers : emptyLayout.coversDiagram oneAddDiagram = true := by decide +kernel

def oaChainCheck (a b : Nat) : Option (Nat × Option (Nat × List Nat × Option Nat)) :=
  (WiringDiagram.runner (evmOpSem 0) evmAsBool oneAddDiagram 10
    ⟨.box 0 0 0, [word a, word b], emptyState⟩).map fun found =>
    let res := lowerDiagram_run (cd := zeroCD) (b := oaCode) (addr := oaAddr)
      (Rel := emptyLayout.Framed (fun h => h ≡ PRSA.unit)) (MemF := fun h => h ≡ PRSA.unit)
      (spill := []) (mh₀ := PRSA.unit)
      oaLowered oaListingEq oaClosed oaBound oaInj evmAsBool_wordOf (EvmLower.evmOpSem_outArity 0)
      (evmOpCode_sound_boxes (L := emptyLayout) (F := fun h => h ≡ PRSA.unit) rfl oaCovers zeroCD)
      (inVals := [word a, word b]) rfl rfl .refl (emptySpillStar PRSA.unit) .refl found.2 emptyFramed
    (chainSteps oaCode res.2.1, checkEnds res.2.2)

set_option smartUnfolding false in
example : oaChainCheck 17 25 ≡ some (5, some (0, [42], none)) := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'Sonatina.Checks.EvmLowerSim._example' has type
  Identity (oaChainCheck 17 25) (oaChainCheck 17 25)
but it is expected to have type
  Identity (oaChainCheck 17 25) (some (7, some (0, [42], none)))
-/
#guard_msgs in
set_option smartUnfolding false in
example : oaChainCheck 17 25 ≡ some (7, some (0, [42], none)) := by kernel_rfl

/-! #### Branch + stack shuffle + shared-code `Para_×` `ADD` + return landing -/

private def sharedBranchDiagram : WiringDiagram evmSig :=
  { outerIn := [[.word, .word, .word]]
    outerOut := [[.word]]
    boxes :=
      [ { kind := .branch .word, bypass := [[.word, .word]] }
      , { kind := .op .add, bypass := [[.word], [.word]] }
      , { kind := .op .add, bypass := [[]] }
      , { kind := .op .sub, bypass := [[]] } ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [0, 0, 1]⟩, some ⟨.box 1 1 0, [1, 0, 1]⟩]
      , [some ⟨.box 2 0 0, [1, 0]⟩, some ⟨.box 3 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩] ] }

private theorem sbLowers : (lowerDiagram evmOpCode sharedBranchDiagram).isSome = true := by
  decide +kernel
private def sbListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode sharedBranchDiagram).get sbLowers
private theorem sbLowered : lowerDiagram evmOpCode sharedBranchDiagram = some sbListing :=
  Option.eq_some_of_isSome sbLowers
private theorem sbTypedSome :
    (Bytecode.ofListing Prod.snd (Entry.words 3) (Entry.words 1) sbListing).isSome = true := by
  decide +kernel
@[irreducible] private def sbTyped : (K : Intf EvmLabel) ×
    Bytecode evmTarget Prod.snd (Entry.words 3) (Entry.words 1) K :=
  (Bytecode.ofListing Prod.snd (Entry.words 3) (Entry.words 1) sbListing).get sbTypedSome
@[irreducible] private def sbCode :
    Bytecode evmTarget Prod.snd (Entry.words 3) (Entry.words 1) sbTyped.1 := sbTyped.2
private theorem sbClosed : sbTyped.1.imp = [] := by decide +kernel
private theorem sbListingEq : sbCode.listing = sbListing := by kernel_rfl
private def sbAddr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 sbListing
private theorem sbBound : ∀ ℓ ∈ binders sbListing, sbAddr ℓ < 2 ^ 16 := by decide +kernel
private theorem sbInj :
    ∀ ℓ ∈ binders sbListing, ∀ ℓ' ∈ binders sbListing, sbAddr ℓ' = sbAddr ℓ → ℓ' = ℓ := by
  decide +kernel
private theorem sbCovers : emptyLayout.coversDiagram sharedBranchDiagram = true := by
  decide +kernel

private def sbCtx := boxesAt_of_listing (addr := sbAddr) sbLowered sbListingEq sbClosed sbBound sbInj
private theorem sbHexit :
    sbCode.listing = sbCtx.exit.1 ++ [Point.label (exitLabel sharedBranchDiagram)] :=
  sbListingEq.trans ((lowerDiagram_eq_some sbLowered).2.2.2.2.1.trans (list_append_assoc _ _ _).symm)
private def sbSim :=
  sbCtx.stepSim (enc := wordOf) (Rel := emptyLayout.Framed (fun h => h ≡ PRSA.unit))
    (cd := zeroCD) (MemF := fun h => h ≡ PRSA.unit) sbHexit evmAsBool_wordOf
    (EvmLower.evmOpSem_outArity 0)
    (evmOpCode_sound_boxes (L := emptyLayout) (F := fun h => h ≡ PRSA.unit) rfl sbCovers zeroCD)

def sbLoopStats (flag a b : Nat) : Option (Nat × Option (Nat × List Nat × Option Nat)) :=
  (WiringDiagram.runner (evmOpSem 0) evmAsBool sharedBranchDiagram 10
    ⟨.box 0 0 0, [word a, word b, word flag], emptyState⟩).map fun found =>
    let ent := lowerDiagram_entry_sim (enc := wordOf)
      (Rel := emptyLayout.Framed (fun h => h ≡ PRSA.unit)) (cd := zeroCD)
      (MemF := fun h => h ≡ PRSA.unit) (spill := []) (mh₀ := PRSA.unit)
      sbLowered sbListingEq sbCtx (inVals := [word flag, word a, word b]) rfl rfl rfl rfl .refl
      (emptySpillStar PRSA.unit) emptyFramed
    let body := sbSim.run found.2 ent.1 ent.2.2
    let loop := Loop.afterSteps ent.2.1 body.2.1
    (loop.length, checkEnds body.2.2)

set_option smartUnfolding false in
example : sbLoopStats 1 5 3 ≡ some (20, some (0, [13], none)) := by kernel_rfl

set_option smartUnfolding false in
example : sbLoopStats 0 5 3 ≡ some (18, some (0, [5], none)) := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'Sonatina.Checks.EvmLowerSim._example' has type
  Identity (sbLoopStats 1 5 3) (sbLoopStats 1 5 3)
but it is expected to have type
  Identity (sbLoopStats 1 5 3) (some (20, some (0, [14], none)))
-/
#guard_msgs in
set_option smartUnfolding false in
example : sbLoopStats 1 5 3 ≡ some (20, some (0, [14], none)) := by kernel_rfl

/-! ### 5. Axiom guards -/

/-! #### `Sonatina.ListNat` -/

/-- info: 'Sonatina.ListNat.identityOfNatEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.identityOfNatEq

/-- info: 'Sonatina.ListNat.identityOfListEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.identityOfListEq

/-- info: 'Sonatina.ListNat.identityOfOptionEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.identityOfOptionEq

/-- info: 'Sonatina.ListNat.iteElim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.iteElim

/-- info: 'Sonatina.ListNat.diteElim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.diteElim

/-- info: 'Sonatina.ListNat.thenOfSome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.thenOfSome

/-- info: 'Sonatina.ListNat.elseOfSome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.elseOfSome

/-- info: 'Sonatina.ListNat.lengthAppend' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.lengthAppend

/-- info: 'Sonatina.ListNat.elemOfMem' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.elemOfMem

/-- info: 'Sonatina.ListNat.nodup_append_of_parts' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.ListNat.nodup_append_of_parts

/-! #### `Sonatina.BytecodePositions` -/

/-- info: 'Sonatina.Chain.advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Chain.advance

/-- info: 'Sonatina.Chain.runOfLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Chain.runOfLoop

/-- info: 'Sonatina.label_split_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.label_split_unique

/-- info: 'Sonatina.Bytecode.Goes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.Goes

/-- info: 'Sonatina.Bytecode.Goes.ofLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.Goes.ofLoop

/-- info: 'Sonatina.Bytecode.runsOfLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.runsOfLoop

/-- info: 'Sonatina.Bytecode.goes_next' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.goes_next

/-- info: 'Sonatina.Bytecode.goes_stop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.goes_stop

/-- info: 'Sonatina.Bytecode.goes_jump' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.goes_jump

/-- info: 'Sonatina.VerifiedBytecode.goes_straight' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.goes_straight

/-! #### `Sonatina.EvmStackRun` and `Sonatina.EvmLowerEquations` -/

/-- info: 'Sonatina.runSymStackRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.runSymStackRun

/-- info: 'Sonatina.popsRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.popsRun

/-- info: 'Sonatina.pops_stackRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pops_stackRun

/-- info: 'Sonatina.shuffleRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.shuffleRun

/-- info: 'Sonatina.firstAtOfMem' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.firstAtOfMem

/-- info: 'Sonatina.concatCases_nth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.concatCases_nth

/-- info: 'Sonatina.transfer_eq_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.transfer_eq_some

/-- info: 'Sonatina.lowerDiagram_eq_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_eq_some

/-- info: 'Sonatina.boxLanding_branch' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.boxLanding_branch

/-- info: 'Sonatina.boxLanding_op' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.boxLanding_op

/-- info: 'Sonatina.lowerDiagram_wellShaped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_wellShaped

/-- info: 'Sonatina.lowerDiagram_binders_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_binders_nodup

/-- info: 'Sonatina.lowerDiagram_references' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_references

/-- info: 'Sonatina.lowerDiagram_returns_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_returns_nodup

/-- info: 'Sonatina.lowerDiagram_size' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_size

/-- info: 'Sonatina.lowerDiagram_nodup_around' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_nodup_around

/-! #### `Sonatina.EvmPositions` and `Sonatina.EvmLowerSound` -/

/-- info: 'Sonatina.PointsAt.goes_shuffle' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PointsAt.goes_shuffle

/-- info: 'Sonatina.PointsAt.goes_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PointsAt.goes_return

/-- info: 'Sonatina.Layout.Holds.ofSame' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.Holds.ofSame

/-- info: 'Sonatina.OpSem.stepOutcome_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepOutcome_ok

/-- info: 'Sonatina.sound_binary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.sound_binary

/-- info: 'Sonatina.EvmLower.Ends' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.Ends

/-- info: 'Sonatina.BoxesAt.transfer_sim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BoxesAt.transfer_sim

/-- info: 'Sonatina.boxesAt_of_listing' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.boxesAt_of_listing

/-- info: 'Sonatina.lowerDiagram_entry_sim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_entry_sim

/-- info: 'Sonatina.StepView' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StepView

/-- info: 'Sonatina.stepView' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.stepView

/-- info: 'Sonatina.BoxesAt.op_entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BoxesAt.op_entry

/-- info: 'Sonatina.BoxesAt.stepSim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BoxesAt.stepSim

/-- info: 'Sonatina.lowerDiagram_loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_loop

/-- info: 'Sonatina.lowerDiagram_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_run

/-- info: 'Sonatina.lowerDiagram_entry_stk_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_entry_stk_le

/-- info: 'Sonatina.outerStk_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.outerStk_le

/-- info: 'Sonatina.outerInSpill_le_spillSlots' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.outerInSpill_le_spillSlots

/-- info: 'Sonatina.outerOutSpill_le_spillSlots' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.outerOutSpill_le_spillSlots

/-- info: 'Sonatina.Checks.EvmLowerSim.exchangeTopRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerSim.exchangeTopRun

/-- info: 'Sonatina.Checks.EvmLowerSim.spreadRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerSim.spreadRun

/-- info: 'Sonatina.Checks.EvmLowerSim.rev16Run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerSim.rev16Run

/-- info: 'Sonatina.Checks.EvmLowerSim.dropDup16Run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerSim.dropDup16Run

/-- info: 'Sonatina.Checks.EvmLowerSim.oaChainCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerSim.oaChainCheck

/-- info: 'Sonatina.Checks.EvmLowerSim.sbLoopStats' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerSim.sbLoopStats

end Sonatina.Checks.EvmLowerSim
