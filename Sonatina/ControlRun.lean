import Prelude
import Sonatina.Control
import Sonatina.DiagramRun
import Sonatina.ListNat

/-!
# Constructive runs of Layer 2 control combinators

`Type`-valued runs (`DiagRun`) for every Layer 2 control combinator of `Sonatina.Control`:
`wire`, `opBox`, `branch`, `mapExits`, `seq`, `iterate`, and `cond`.

- Constructive `Option` list mapping (`mapMOpt`) identical to `List.mapM` (`mapMEqMapMOpt`) and
  port-pulling identities (`pullPortsAppend`, `pullPortsCompose`, `pullPortsRange`,
  `pullPortsPrefix`, `pullPortsShift`).
- Unified exit-redirection embedding (`RedirectEmbed`, `redirectRun`, `redirectDiagRun`) covering
  both left composition (`seqWith`) and loop feedback (`iterateWith`), paired with `StepSim`
  (`mapExitsSim`, `seqRightSim`) and `Prelude.Loop.elim` (`iterateRun`).
- Axiom-free alignment proofs for all combinators (`wireAligned` through `condAligned`).

Every declaration in this module is axiom-free.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Sonatina.ListNat
open scoped Prelude

/-! ### Constructive `mapMOpt`, list indexing, and `PolyMap.pullPorts` helpers -/

/-- Option cons step for structural `mapMOpt`. -/
def optCons {α : Type} (c : Option α) (r : Option (List α)) : Option (List α) :=
  match c with
  | none => none
  | some y => r.map (y :: ·)

/-- Structural-recursion `Option` map over lists. -/
def mapMOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => optCons (f x) (mapMOpt f xs)

/-- Decomposition of `optCons c r ≡ some ys`. -/
def optConsSome {α : Type} {c : Option α} {r : Option (List α)} {ys : List α} :
    optCons c r ≡ some ys →
      (y : α) × (r' : List α) × (c ≡ some y) × (r ≡ some r') × (y :: r' ≡ ys) :=
  match c with
  | none => fun h => (Identity.noneNotSome h).elim
  | some y => fun h =>
      let ⟨r', hr', heq⟩ := optionMapSome r h
      ⟨y, r', Identity.refl, hr', heq⟩

private def reverseAuxAppend {α : Type} : (xs acc : List α) →
    xs.reverseAux acc ≡ xs.reverse ++ acc
  | [], _ => Identity.refl
  | x :: xs, acc =>
      (reverseAuxAppend xs (x :: acc)).trans
        ((Identity.cong (xs.reverse ++ ·) (Identity.refl : x :: acc ≡ [x] ++ acc)).trans
          ((Identity.ofEq (list_append_assoc xs.reverse [x] acc)).symm.trans
            (Identity.cong (· ++ acc) (reverseAuxAppend xs [x]).symm)))

private def reverseCons {α : Type} (x : α) (xs : List α) : (x :: xs).reverse ≡ xs.reverse ++ [x] :=
  reverseAuxAppend xs [x]

private def optionMapId {α : Type} : (o : Option α) → o.map (fun x => x) ≡ o
  | none => Identity.refl
  | some _ => Identity.refl

private def optionMapMap {α β γ : Type} (f : α → β) (g : β → γ) :
    (o : Option α) → (o.map f).map g ≡ o.map (fun x => g (f x))
  | none => Identity.refl
  | some _ => Identity.refl

private def optionMapCongr {α β : Type} {f g : α → β} (h : (a : α) → f a ≡ g a) :
    (o : Option α) → o.map f ≡ o.map g
  | none => Identity.refl
  | some a => Identity.cong some (h a)

private def mapMLoopStep {α β : Type} (f : α → Option β) (xs : List α) (acc : List β)
    (ih : (b : β) → List.mapM.loop f xs (b :: acc) ≡ (mapMOpt f xs).map ((b :: acc).reverse ++ ·)) :
    (fx : Option β) →
      Option.bind fx (fun b => List.mapM.loop f xs (b :: acc)) ≡
        (optCons fx (mapMOpt f xs)).map (acc.reverse ++ ·)
  | none => Identity.refl
  | some b =>
      (ih b).trans
        ((optionMapCongr
            (fun ys =>
              (Identity.cong (· ++ ys) (reverseCons b acc)).trans
                (appendSingleAppend b ys acc.reverse))
            (mapMOpt f xs)).trans
          (optionMapMap (b :: ·) (acc.reverse ++ ·) (mapMOpt f xs)).symm)

private def mapMLoopEq {α β : Type} (f : α → Option β) :
    (xs : List α) → (acc : List β) →
      List.mapM.loop f xs acc ≡ (mapMOpt f xs).map (acc.reverse ++ ·)
  | [], acc => Identity.cong some (appendNil acc.reverse).symm
  | x :: xs, acc =>
      mapMLoopStep f xs acc (fun b => mapMLoopEq f xs (b :: acc)) (f x)

/-- `List.mapM` on `Option` is identical to structural `mapMOpt`. -/
def mapMEqMapMOpt {α β : Type} (f : α → Option β) (xs : List α) :
    xs.mapM f ≡ mapMOpt f xs :=
  (mapMLoopEq f xs []).trans (optionMapId (mapMOpt f xs))

/-- `mapMOpt` on appended lists. -/
def mapMOptAppend {α β : Type} {f : α → Option β} :
    (xs ys : List α) → {a b : List β} →
      mapMOpt f xs ≡ some a → mapMOpt f ys ≡ some b → mapMOpt f (xs ++ ys) ≡ some (a ++ b)
  | [], _, _, b, ha, hb =>
      Identity.transport (fun a' => mapMOpt f _ ≡ some (a' ++ b)) (Identity.someInject ha) hb
  | _ :: xs, ys, _, b, ha, hb =>
      let ⟨_, _, hfx, ha', heq⟩ := optConsSome ha
      let ih := mapMOptAppend xs ys ha' hb
      (Identity.cong₂ optCons hfx ih).trans
        (Identity.cong (fun t => some (t ++ b)) heq)

/-- `mapMOpt` preserves list length. -/
def mapMOptLength {α β : Type} {f : α → Option β} :
    (xs : List α) → {ys : List β} → mapMOpt f xs ≡ some ys → ys.length ≡ xs.length
  | [], _, h => Identity.cong List.length (Identity.someInject h).symm
  | _ :: xs, _, h =>
      let ⟨_, _, _, hys', heq⟩ := optConsSome h
      (Identity.cong List.length heq.symm).trans
        (Identity.cong (· + 1) (mapMOptLength xs hys'))

/-- Elementwise indexing of a successful `mapMOpt`. -/
def mapMOptNth {α β : Type} {f : α → Option β} :
    (xs : List α) → {ys : List β} → mapMOpt f xs ≡ some ys →
      (i : Nat) → {x : α} → nth? xs i ≡ some x → nth? ys i ≡ f x
  | [], _, _, _, _, hx => (Identity.noneNotSome hx).elim
  | _ :: xs, _, h, i, _, hx =>
      let ⟨_, _, hfa, hys', heq⟩ := optConsSome h
      match i, hx with
      | 0, hx =>
          (Identity.cong (fun l => nth? l 0) heq.symm).trans
            (hfa.symm.trans (Identity.cong f (Identity.someInject hx)))
      | k + 1, hx =>
          (Identity.cong (fun l => nth? l (k + 1)) heq.symm).trans
            (mapMOptNth xs hys' k hx)

/-- Pointwise congruence of `mapMOpt` on list members. -/
def mapMOptCongr {α β : Type} {f g : α → Option β} :
    (xs : List α) → ((x : α) → x ∈ xs → f x ≡ g x) → mapMOpt f xs ≡ mapMOpt g xs
  | [], _ => Identity.refl
  | x :: xs, h =>
      Identity.cong₂ optCons (h x (List.Mem.head _))
        (mapMOptCongr xs (fun y hy => h y (List.Mem.tail _ hy)))

theorem mapMOpt_mem_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, mapMOpt f xs = some ys →
      ∀ {x : α}, x ∈ xs → ∃ y, f x = some y
  | [], _, _, _, hx => nomatch hx
  | _ :: xs, _, h, _, hx => by
      have ⟨b, _, hfa, hys', _⟩ := optConsSome (Identity.ofEq h)
      cases hx with
      | head => exact ⟨b, hfa.toEq⟩
      | tail _ hm => exact mapMOpt_mem_isSome hys'.toEq hm

/-- Extracting the value of a member from a successful `mapMOpt`. -/
def mapMOptMemSome {α β : Type} {f : α → Option β}
    {xs : List α} {ys : List β} (h : mapMOpt f xs ≡ some ys)
    {x : α} (hx : x ∈ xs) : (y : β) × (f x ≡ some y) :=
  valueOfSome (f x) (mapMOpt_mem_isSome h.toEq hx)

/-- Building a successful `mapMOpt` from a witness at each list member. -/
def mapMOptOfForall {α β : Type} {f : α → Option β} :
    (xs : List α) → ((x : α) → x ∈ xs → (y : β) × (f x ≡ some y)) →
      (ys : List β) × (mapMOpt f xs ≡ some ys)
  | [], _ => ⟨[], Identity.refl⟩
  | x :: xs, h =>
      let ⟨y, hy⟩ := h x (List.Mem.head _)
      let ⟨ys, hys⟩ := mapMOptOfForall xs (fun z hz => h z (List.Mem.tail _ hz))
      ⟨y :: ys, Identity.cong₂ optCons hy hys⟩

/-- Indexing into the left part of an appended list. -/
def nthAppendLeft {α : Type} : (xs ys : List α) → (i : Nat) → i < xs.length →
    nth? (xs ++ ys) i ≡ nth? xs i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => Identity.refl
  | _ :: xs, ys, i + 1, h => nthAppendLeft xs ys i (Nat.lt_of_succ_lt_succ h)

/-- Indexing into the right part of an appended list at `xs.length + k`. -/
def nthAppendRight {α : Type} : (xs ys : List α) → (k : Nat) →
    nth? (xs ++ ys) (xs.length + k) ≡ nth? ys k
  | [], ys, k => Identity.cong (nth? ys) (zeroAdd k)
  | _ :: xs, ys, k =>
      (Identity.cong (nth? (_ :: (xs ++ ys))) (succAdd xs.length k)).trans
        (nthAppendRight xs ys k)

private def addCommNat : (a b : Nat) → a + b ≡ b + a
  | 0, b => zeroAdd b
  | a + 1, b => (succAdd a b).trans (Identity.cong (· + 1) (addCommNat a b))

/-- Indexing into the right part of an appended list at `k + xs.length`. -/
def nthAppendRight' {α : Type} (xs ys : List α) (k : Nat) :
    nth? (xs ++ ys) (k + xs.length) ≡ nth? ys k :=
  (Identity.cong (nth? (xs ++ ys)) (addCommNat k xs.length)).trans (nthAppendRight xs ys k)

/-- `nth?` commutes with `List.map`. -/
def nthMap {α β : Type} (f : α → β) : (xs : List α) → (i : Nat) →
    nth? (xs.map f) i ≡ (nth? xs i).map f
  | [], _ => Identity.refl
  | _ :: _, 0 => Identity.refl
  | _ :: xs, i + 1 => nthMap f xs i

/-- `nthD` agrees with `nth?` when present. -/
def nthDOfNth {α : Type} {xs : List α} {i : Nat} {x : α} (d : α) (h : nth? xs i ≡ some x) :
    nthD xs i d ≡ x :=
  Identity.cong (fun o => match o with | some v => v | none => d) h

/-- An in-bounds index has an element under `nth?`. -/
def nthOfLtLen {α : Type} : (xs : List α) → (i : Nat) → i < xs.length →
    (x : α) × (nth? xs i ≡ some x)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, Identity.refl⟩
  | _ :: xs, i + 1, h => nthOfLtLen xs i (Nat.lt_of_succ_lt_succ h)

/-- `WiringDiagram.splitAt` splits an append at the prefix length. -/
def splitAtAppend {α : Type} : (xs ys : List α) →
    WiringDiagram.splitAt xs.length (xs ++ ys) ≡ (xs, ys)
  | [], _ => Identity.refl
  | x :: xs, ys =>
      Identity.cong (fun p => (x :: p.1, p.2)) (splitAtAppend xs ys)

/-- `indexOf?` returns an index pointing back to the element. -/
def indexOfNth {α : Type} [DecidableEq α] {x : α} :
    (xs : List α) → {i : Nat} → indexOf? x xs ≡ some i → nth? xs i ≡ some x
  | [], _, h => (Identity.noneNotSome h).elim
  | y :: ys, i, h =>
      iteElim
        (fun o => o ≡ some i → nth? (y :: ys) i ≡ some x)
        (inferInstance : Decidable (x = y))
        (fun hxy heq =>
          let hi : 0 ≡ i := Identity.someInject heq
          Identity.transport (fun k => nth? (y :: ys) k ≡ some x) hi
            (Identity.cong some (Identity.ofEq hxy.symm)))
        (fun _ heq =>
          let ⟨_, hj, hji⟩ := optionMapSome (indexOf? x ys) heq
          Identity.transport (fun k => nth? (y :: ys) k ≡ some x) hji (indexOfNth ys hj))
        h

/-- Pulling concatenated port lists yields concatenated values. -/
def pullPortsAppend {α : Type} {p₁ p₂ : List Nat} {xs a b : List α}
    (h₁ : PolyMap.pullPorts p₁ xs ≡ some a) (h₂ : PolyMap.pullPorts p₂ xs ≡ some b) :
    PolyMap.pullPorts (p₁ ++ p₂) xs ≡ some (a ++ b) :=
  (mapMEqMapMOpt _ (p₁ ++ p₂)).trans
    (mapMOptAppend p₁ p₂ ((mapMEqMapMOpt _ p₁).symm.trans h₁) ((mapMEqMapMOpt _ p₂).symm.trans h₂))

private def pullPortsComposeOpt {α : Type} {src mid : List α} {p₁ : List Nat}
    (h₁ : mapMOpt (nth? src) p₁ ≡ some mid) :
    (p₂ : List Nat) → {dst : List α} → mapMOpt (nth? mid) p₂ ≡ some dst →
      mapMOpt (nth? src) (p₂.map fun j => nthD p₁ j 0) ≡ some dst
  | [], _, h₂ => h₂
  | j :: rest, _, h₂ =>
      let ⟨_, _, hmj, hds, heq⟩ := optConsSome h₂
      let hj_lt : j < p₁.length :=
        Identity.transport (fun n => j < n) (mapMOptLength p₁ h₁) (nth?_lt_len hmj.toEq)
      let ⟨_, hk⟩ := nthOfLtLen p₁ j hj_lt
      let hsrc : nth? src (nthD p₁ j 0) ≡ some _ :=
        (Identity.cong (nth? src) (nthDOfNth 0 hk)).trans
          ((mapMOptNth p₁ h₁ j hk).symm.trans hmj)
      let ih := pullPortsComposeOpt h₁ rest hds
      (Identity.cong₂ optCons hsrc ih).trans (Identity.cong some heq)

/-- Composition of two port pulls. -/
def pullPortsCompose {α : Type} {src mid dst : List α} {p₁ p₂ : List Nat}
    (h₁ : PolyMap.pullPorts p₁ src ≡ some mid) (h₂ : PolyMap.pullPorts p₂ mid ≡ some dst) :
    PolyMap.pullPorts (p₂.map fun j => nthD p₁ j 0) src ≡ some dst :=
  (mapMEqMapMOpt _ _).trans
    (pullPortsComposeOpt ((mapMEqMapMOpt _ _).symm.trans h₁) p₂ ((mapMEqMapMOpt _ _).symm.trans h₂))

private def rangeLoopAppend : (n : Nat) → (acc : List Nat) →
    List.range.loop n acc ≡ List.range n ++ acc
  | 0, _ => Identity.refl
  | n + 1, acc =>
      (rangeLoopAppend n (n :: acc)).trans
        ((Identity.ofEq (list_append_assoc (List.range n) [n] acc)).symm.trans
          (Identity.cong (· ++ acc) (rangeLoopAppend n [n]).symm))

private def rangeSucc (n : Nat) : List.range (n + 1) ≡ List.range n ++ [n] :=
  rangeLoopAppend n [n]

private def takeAppendSingle {α : Type} : (xs : List α) → (k : Nat) → {x : α} →
    nth? xs k ≡ some x → xs.take (k + 1) ≡ xs.take k ++ [x]
  | [], _, _, h => (Identity.noneNotSome h).elim
  | _ :: _, 0, _, h => Identity.cong (fun v => [v]) (Identity.someInject h)
  | a :: xs, k + 1, _, h => Identity.cong (a :: ·) (takeAppendSingle xs k h)

private def takeLength {α : Type} : (xs : List α) → xs.take xs.length ≡ xs
  | [] => Identity.refl
  | x :: xs => Identity.cong (x :: ·) (takeLength xs)

private def takeAppendLeft {α : Type} : (xs ys : List α) → (xs ++ ys).take xs.length ≡ xs
  | [], _ => Identity.refl
  | x :: xs, ys => Identity.cong (x :: ·) (takeAppendLeft xs ys)

private def pullPortsRangeTake {α : Type} (xs : List α) : (k : Nat) → k ≤ xs.length →
    mapMOpt (nth? xs) (List.range k) ≡ some (xs.take k)
  | 0, _ => Identity.refl
  | k + 1, hk =>
      let ⟨x, hx⟩ := nthOfLtLen xs k hk
      let ih := pullPortsRangeTake xs k (Nat.le_of_succ_le hk)
      let hsingle : mapMOpt (nth? xs) [k] ≡ some [x] :=
        Identity.cong (fun c => optCons c (some [])) hx
      (Identity.cong (mapMOpt (nth? xs)) (rangeSucc k)).trans
        ((mapMOptAppend (List.range k) [k] ih hsingle).trans
          (Identity.cong some (takeAppendSingle xs k hx).symm))

/-- Pulling `List.range xs.length` returns `xs`. -/
def pullPortsRange {α : Type} (xs : List α) :
    PolyMap.pullPorts (List.range xs.length) xs ≡ some xs :=
  (mapMEqMapMOpt _ _).trans
    ((pullPortsRangeTake xs xs.length (Nat.le_refl _)).trans
      (Identity.cong some (takeLength xs)))

/-- Pulling `List.range kv.length` from `kv ++ cv` returns `kv`. -/
def pullPortsPrefix {α : Type} (kv cv : List α) :
    PolyMap.pullPorts (List.range kv.length) (kv ++ cv) ≡ some kv :=
  let hle : kv.length ≤ (kv ++ cv).length :=
    Identity.transport (fun n => kv.length ≤ n) (lengthAppend kv cv).symm (Nat.le_add_right _ _)
  (mapMEqMapMOpt _ _).trans
    ((pullPortsRangeTake (kv ++ cv) kv.length hle).trans
      (Identity.cong some (takeAppendLeft kv cv)))

private def pullPortsShiftOpt {α : Type} (xs : List α) {ys : List α} :
    (ps : List Nat) → {zs : List α} → mapMOpt (nth? ys) ps ≡ some zs →
      mapMOpt (nth? (xs ++ ys)) (ps.map (xs.length + ·)) ≡ some zs
  | [], _, h => h
  | p :: ps, _, h =>
      let ⟨_, _, hyp, hzs', heq⟩ := optConsSome h
      let hcell : nth? (xs ++ ys) (xs.length + p) ≡ some _ :=
        (nthAppendRight xs ys p).trans hyp
      (Identity.cong₂ optCons hcell (pullPortsShiftOpt xs ps hzs')).trans (Identity.cong some heq)

/-- Pulling shifted port indices past a prefix `xs` pulls from the suffix `ys`. -/
def pullPortsShift {α : Type} (xs : List α) {ps : List Nat} {ys zs : List α}
    (h : PolyMap.pullPorts ps ys ≡ some zs) :
    PolyMap.pullPorts (ps.map (xs.length + ·)) (xs ++ ys) ≡ some zs :=
  (mapMEqMapMOpt _ _).trans (pullPortsShiftOpt xs ps ((mapMEqMapMOpt _ _).symm.trans h))

/-! ### `Type`-valued Layer 2 control combinator runs -/

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  [DecidableEq Eff] {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

/-- A `Type`-valued run of a wiring diagram starting from outer input case `0`. -/
abbrev DiagRun (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) (v : List (Tagged Val)) (s : State Part) (e : End Val Part) : Type :=
  (c : Config Val Part) × (entryConfig w 0 v s ≡ some c) × Run sem asBool w c e

/-- Rename the exit case of a diagram outcome. -/
def mapExitEnd (g : Nat → Nat) : End Val Part → End Val Part
  | .inl h => .inl h
  | .inr (k, vs, s) => .inr (g k, vs, s)

/-- Rename the exit case of a destination. -/
def mapExitDest (g : Nat → Nat) : Dest → Dest
  | .exit c => .exit (g c)
  | .box i m c => .box i m c

/-- Rename the exit case of a configuration. -/
def mapExitConfig (g : Nat → Nat) (c : Config Val Part) : Config Val Part :=
  ⟨mapExitDest g c.dest, c.vals, c.state⟩

/-- Shift box indices in a configuration. -/
def shiftConfig (offset : Nat) (c : Config Val Part) : Config Val Part :=
  ⟨c.dest.shift offset, c.vals, c.state⟩

private def mkCfg (s : State Part) (p : Dest × List (Tagged Val)) : Config Val Part :=
  ⟨p.1, p.2, s⟩

private def routeValsMap {α : Type} (r : WireRoute) (vals : List α) :
    routeVals r vals ≡ (PolyMap.pullPorts r.portSrc vals).map fun v => (r.dest, v) :=
  let step : (o : Option (List α)) →
      (match o with | some dstVals => some (r.dest, dstVals) | none => none) ≡ o.map (fun v => (r.dest, v))
    | some _ => Identity.refl
    | none => Identity.refl
  step (PolyMap.pullPorts r.portSrc vals)

private def routeValsOfPull {α : Type} (r : WireRoute) {vals vs : List α}
    (h : PolyMap.pullPorts r.portSrc vals ≡ some vs) :
    routeVals r vals ≡ some (r.dest, vs) :=
  (routeValsMap r vals).trans (Identity.cong (Option.map fun v => (r.dest, v)) h)

private def pullOfRouteVals {α : Type} {r : WireRoute} {vals : List α} {p : Dest × List α}
    (h : routeVals r vals ≡ some p) :
    (r.dest ≡ p.1) × (PolyMap.pullPorts r.portSrc vals ≡ some p.2) :=
  let ⟨_, hp, heq⟩ := optionMapSome (PolyMap.pullPorts r.portSrc vals) ((routeValsMap r vals).symm.trans h)
  ⟨Identity.cong Prod.fst heq, hp.trans (Identity.cong some (Identity.cong Prod.snd heq))⟩

private def routeValsShift {α : Type} (offset : Nat) {r : WireRoute} {vals vs : List α} {d : Dest}
    (h : routeVals r vals ≡ some (d, vs)) :
    routeVals (r.shift offset) vals ≡ some (d.shift offset, vs) :=
  let ⟨hd, hp⟩ := pullOfRouteVals h
  Identity.transport (fun d' => routeVals (r.shift offset) vals ≡ some (d'.shift offset, vs)) hd
    (routeValsOfPull (r.shift offset) hp)

private def routeValsMapExit {α : Type} (g : Nat → Nat) {r : WireRoute} {vals vs : List α} {d : Dest}
    (h : routeVals r vals ≡ some (d, vs)) :
    routeVals (r.mapExit g) vals ≡ some (mapExitDest g d, vs) :=
  let ⟨hd, hp⟩ := pullOfRouteVals h
  let step : (d₀ : Dest) → r.dest ≡ d₀ → routeVals (r.mapExit g) vals ≡ some (mapExitDest g d₀, vs)
    | .exit c, h0 =>
        let hr : r.mapExit g ≡ ⟨.exit (g c), r.portSrc⟩ :=
          Identity.cong (fun dd => match dd with
            | .exit k => (⟨.exit (g k), r.portSrc⟩ : WireRoute)
            | .box i m k => ⟨.box i m k, r.portSrc⟩) h0
        Identity.transport (fun rt => routeVals rt vals ≡ some (.exit (g c), vs)) hr.symm
          (routeValsOfPull ⟨.exit (g c), r.portSrc⟩ hp)
    | .box i m c, h0 =>
        let hr : r.mapExit g ≡ ⟨.box i m c, r.portSrc⟩ :=
          Identity.cong (fun dd => match dd with
            | .exit k => (⟨.exit (g k), r.portSrc⟩ : WireRoute)
            | .box i m k => ⟨.box i m k, r.portSrc⟩) h0
        Identity.transport (fun rt => routeVals rt vals ≡ some (.box i m c, vs)) hr.symm
          (routeValsOfPull ⟨.box i m c, r.portSrc⟩ hp)
  Identity.transport (fun d' => routeVals (r.mapExit g) vals ≡ some (mapExitDest g d', vs)) hd
    (step r.dest Identity.refl)

/-- `Type`-valued run of `wire`. -/
def wireRun (inTys outTys : List Ty) {portSrc : List Nat} {v v' : List (Tagged Val)}
    (s : State Part) (hp : PolyMap.pullPorts portSrc v ≡ some v') :
    DiagRun sem asBool (wire (S := S) inTys outTys portSrc) v s (.inr (0, v', s)) :=
  ⟨⟨.exit 0, v', s⟩,
    Identity.cong (Option.map (mkCfg s)) (routeValsOfPull ⟨.exit 0, portSrc⟩ hp),
    .exit Identity.refl⟩

/-- `Type`-valued run of `opBox` on a successful operation step. -/
def opBoxRunOk (o : S.Op) (passTys : List Ty) {pass args outs : List (Tagged Val)}
    {s s' : State Part} (hpass : pass.length ≡ passTys.length)
    (hargs : args.length ≡ (S.inVals o).length) (houts : outs.length ≡ (S.outVals o).length)
    (hstep : sem.stepOutcome o args s ≡ .ok (outs, s')) :
    DiagRun sem asBool (opBox o passTys) (pass ++ args) s (.inr (0, pass ++ outs, s')) :=
  let hpullIn : PolyMap.pullPorts (List.range (passTys.length + (S.inVals o).length)) (pass ++ args) ≡
      some (pass ++ args) :=
    Identity.transport
      (fun n => PolyMap.pullPorts (List.range n) (pass ++ args) ≡ some (pass ++ args))
      ((lengthAppend pass args).trans (Identity.cong₂ (· + ·) hpass hargs))
      (pullPortsRange (pass ++ args))
  let hpullOut : PolyMap.pullPorts (List.range (passTys.length + (S.outVals o).length)) (pass ++ outs) ≡
      some (pass ++ outs) :=
    Identity.transport
      (fun n => PolyMap.pullPorts (List.range n) (pass ++ outs) ≡ some (pass ++ outs))
      ((lengthAppend pass outs).trans (Identity.cong₂ (· + ·) hpass houts))
      (pullPortsRange (pass ++ outs))
  let hsplit : splitAt passTys.length (pass ++ args) ≡ (pass, args) :=
    Identity.transport (fun n => splitAt n (pass ++ args) ≡ (pass, args)) hpass (splitAtAppend pass args)
  let hstep1 : step sem asBool (opBox o passTys) ⟨.box 0 0 0, pass ++ args, s⟩ ≡
      some (.inr ⟨.exit 0, pass ++ outs, s'⟩) :=
    (Identity.cong
      (fun p => (kindStep sem asBool 0 p.1 p.2 s (.op o)).bind
        (follow [some ⟨.exit 0, List.range (passTys.length + (S.outVals o).length)⟩]))
      hsplit).trans
      ((Identity.cong
        (fun out =>
          (match out with
            | .ok r => some (some (0, pass ++ r.1, r.2))
            | .stop => some none
            | .fault => none : Option (BoxEnd Val Part)).bind
            (follow [some ⟨.exit 0, List.range (passTys.length + (S.outVals o).length)⟩]))
        hstep).trans
        (Identity.cong
          (fun r : Option (Dest × List (Tagged Val)) =>
            (r.map (mkCfg s')).map (Sum.inr (α := End Val Part)))
          (routeValsOfPull ⟨.exit 0, List.range (passTys.length + (S.outVals o).length)⟩ hpullOut)))
  ⟨⟨.box 0 0 0, pass ++ args, s⟩,
    Identity.cong (Option.map (mkCfg s))
      (routeValsOfPull ⟨.box 0 0 0, List.range (passTys.length + (S.inVals o).length)⟩ hpullIn),
    .next hstep1 (.exit Identity.refl)⟩

/-- `Type`-valued run of `opBox` on a stopping operation step. -/
def opBoxRunStop (o : S.Op) (passTys : List Ty) {pass args : List (Tagged Val)}
    {s : State Part} (hpass : pass.length ≡ passTys.length)
    (hargs : args.length ≡ (S.inVals o).length)
    (hstep : sem.stepOutcome o args s ≡ .stop) :
    DiagRun sem asBool (opBox o passTys) (pass ++ args) s (.inl .stop) :=
  let hpullIn : PolyMap.pullPorts (List.range (passTys.length + (S.inVals o).length)) (pass ++ args) ≡
      some (pass ++ args) :=
    Identity.transport
      (fun n => PolyMap.pullPorts (List.range n) (pass ++ args) ≡ some (pass ++ args))
      ((lengthAppend pass args).trans (Identity.cong₂ (· + ·) hpass hargs))
      (pullPortsRange (pass ++ args))
  let hsplit : splitAt passTys.length (pass ++ args) ≡ (pass, args) :=
    Identity.transport (fun n => splitAt n (pass ++ args) ≡ (pass, args)) hpass (splitAtAppend pass args)
  let hstep1 : step sem asBool (opBox o passTys) ⟨.box 0 0 0, pass ++ args, s⟩ ≡
      some (.inl (.inl .stop)) :=
    (Identity.cong
      (fun p => (kindStep sem asBool 0 p.1 p.2 s (.op o)).bind
        (follow [some ⟨.exit 0, List.range (passTys.length + (S.outVals o).length)⟩]))
      hsplit).trans
      (Identity.cong
        (fun out =>
          (match out with
            | .ok r => some (some (0, pass ++ r.1, r.2))
            | .stop => some none
            | .fault => none : Option (BoxEnd Val Part)).bind
            (follow [some ⟨.exit 0, List.range (passTys.length + (S.outVals o).length)⟩]))
        hstep)
  ⟨⟨.box 0 0 0, pass ++ args, s⟩,
    Identity.cong (Option.map (mkCfg s))
      (routeValsOfPull ⟨.box 0 0 0, List.range (passTys.length + (S.inVals o).length)⟩ hpullIn),
    .exit hstep1⟩

/-- `Type`-valued run of `branch`. -/
def branchRun (boolTy : Ty) (passTys : List Ty) {pass : List (Tagged Val)} {flag : Tagged Val}
    {b : Bool} (s : State Part) (hpass : pass.length ≡ passTys.length)
    (hbool : asBool flag ≡ some b) :
    DiagRun sem asBool (branch (S := S) boolTy passTys) (pass ++ [flag]) s
      (.inr (if b then 0 else 1, pass, s)) :=
  let hpullIn : PolyMap.pullPorts (List.range (passTys.length + 1)) (pass ++ [flag]) ≡
      some (pass ++ [flag]) :=
    Identity.transport
      (fun n => PolyMap.pullPorts (List.range n) (pass ++ [flag]) ≡ some (pass ++ [flag]))
      ((lengthAppendSingle flag pass).trans (Identity.cong (· + 1) hpass))
      (pullPortsRange (pass ++ [flag]))
  let hpullOut : PolyMap.pullPorts (List.range passTys.length) pass ≡ some pass :=
    Identity.transport (fun n => PolyMap.pullPorts (List.range n) pass ≡ some pass)
      hpass (pullPortsRange pass)
  let hsplit : splitAt passTys.length (pass ++ [flag]) ≡ (pass, [flag]) :=
    Identity.transport (fun n => splitAt n (pass ++ [flag]) ≡ (pass, [flag])) hpass
      (splitAtAppend pass [flag])
  let routes : List (Option WireRoute) :=
    [some ⟨.exit 0, List.range passTys.length⟩, some ⟨.exit 1, List.range passTys.length⟩]
  let hfollow : (b' : Bool) →
      follow routes (some (0 * 2 + (if b' then 0 else 1), pass, s)) ≡
        some (.inr ⟨.exit (if b' then 0 else 1), pass, s⟩)
    | true =>
        Identity.cong
          (fun r : Option (Dest × List (Tagged Val)) =>
            (r.map (mkCfg s)).map (Sum.inr (α := End Val Part)))
          (routeValsOfPull ⟨.exit 0, List.range passTys.length⟩ hpullOut)
    | false =>
        Identity.cong
          (fun r : Option (Dest × List (Tagged Val)) =>
            (r.map (mkCfg s)).map (Sum.inr (α := End Val Part)))
          (routeValsOfPull ⟨.exit 1, List.range passTys.length⟩ hpullOut)
  let hkind : Option.map (fun b' => (some (0 * 2 + (if b' then (0 : Nat) else 1), pass, s) : BoxEnd Val Part))
        (asBool flag) ≡
      some (some (0 * 2 + (if b then (0 : Nat) else 1), pass, s)) :=
    Identity.cong (Option.map fun b' => (some (0 * 2 + (if b' then (0 : Nat) else 1), pass, s) : BoxEnd Val Part)) hbool
  let hstep1 : step sem asBool (branch (S := S) boolTy passTys) ⟨.box 0 0 0, pass ++ [flag], s⟩ ≡
      some (.inr ⟨.exit (if b then 0 else 1), pass, s⟩) :=
    (Identity.cong
      (fun p : List (Tagged Val) × List (Tagged Val) =>
        (kindStep sem asBool 0 p.1 p.2 s (.branch boolTy)).bind (follow routes))
      hsplit).trans
      ((Identity.cong (fun x : Option (BoxEnd Val Part) => x.bind (follow routes)) hkind).trans
        (hfollow b))
  ⟨⟨.box 0 0 0, pass ++ [flag], s⟩,
    Identity.cong (Option.map (mkCfg s))
      (routeValsOfPull ⟨.box 0 0 0, List.range (passTys.length + 1)⟩ hpullIn),
    .next hstep1 (.exit Identity.refl)⟩

private def routeConfigMapExit (g : Nat → Nat) (vals : List (Tagged Val)) (s : State Part) :
    (o : Option (Option WireRoute)) → {c : Config Val Part} →
      routeConfig vals s o ≡ some c →
      routeConfig vals s (o.map (Option.map (WireRoute.mapExit g))) ≡ some (mapExitConfig g c)
  | none, _, h => (Identity.noneNotSome h).elim
  | some none, _, h => (Identity.noneNotSome h).elim
  | some (some r), _, h =>
      let ⟨p, hp, hc⟩ := optionMapSome (routeVals r vals) h
      let h1 : routeVals (r.mapExit g) vals ≡ some (mapExitDest g p.1, p.2) := routeValsMapExit g hp
      (Identity.cong (Option.map (mkCfg s)) h1).trans
        (Identity.cong (fun x => some (mapExitConfig g x)) hc)

private def routeConfigShift (offset : Nat) (vals : List (Tagged Val)) (s : State Part) :
    (o : Option (Option WireRoute)) → {c : Config Val Part} →
      routeConfig vals s o ≡ some c →
      routeConfig vals s (o.map (Option.map (WireRoute.shift offset))) ≡ some (shiftConfig offset c)
  | none, _, h => (Identity.noneNotSome h).elim
  | some none, _, h => (Identity.noneNotSome h).elim
  | some (some r), _, h =>
      let ⟨p, hp, hc⟩ := optionMapSome (routeVals r vals) h
      let h1 : routeVals (r.shift offset) vals ≡ some (p.1.shift offset, p.2) := routeValsShift offset hp
      (Identity.cong (Option.map (mkCfg s)) h1).trans
        (Identity.cong (fun x => some (shiftConfig offset x)) hc)

private def followMapExit (g : Nat → Nat) (routes : List (Option WireRoute)) :
    (out : BoxEnd Val Part) → {r : End Val Part ⊕ Config Val Part} →
      follow routes out ≡ some r →
      follow (routes.map (Option.map (WireRoute.mapExit g))) out ≡
        some (Sum.map (mapExitEnd g) (mapExitConfig g) r)
  | none, _, h => Identity.cong (Option.map (Sum.map (mapExitEnd g) (mapExitConfig g))) h
  | some out, _, h =>
      let ⟨_, hc, hr⟩ := optionMapSome (routeConfig out.2.1 out.2.2 (nth? routes out.1)) h
      (Identity.cong (fun o => (routeConfig out.2.1 out.2.2 o).map Sum.inr)
          (nthMap (Option.map (WireRoute.mapExit g)) routes out.1)).trans
        ((Identity.cong (Option.map Sum.inr) (routeConfigMapExit g out.2.1 out.2.2 (nth? routes out.1) hc)).trans
          (Identity.cong (fun x => some (Sum.map (mapExitEnd g) (mapExitConfig g) x)) hr))

private def bindFollowMapExit (g : Nat → Nat) (routes : List (Option WireRoute)) :
    (x : Option (BoxEnd Val Part)) → {r : End Val Part ⊕ Config Val Part} →
      x.bind (follow routes) ≡ some r →
      x.bind (follow (routes.map (Option.map (WireRoute.mapExit g)))) ≡
        some (Sum.map (mapExitEnd g) (mapExitConfig g) r)
  | none, _, h => (Identity.noneNotSome h).elim
  | some out, _, h => followMapExit g routes out h

private def stepMapExit (g : Nat → Nat) (out : Boundary Ty) (w : WiringDiagram S) :
    (c : Config Val Part) → {r : End Val Part ⊕ Config Val Part} →
      step sem asBool w c ≡ some r →
      step sem asBool (mapExits g out w) (mapExitConfig g c) ≡
        some (Sum.map (mapExitEnd g) (mapExitConfig g) r)
  | ⟨.exit _, _, _⟩, _, h =>
      Identity.cong (Option.map (Sum.map (mapExitEnd g) (mapExitConfig g))) h
  | ⟨.box i m _, vals, s⟩, _, h =>
      let stepO : (o : Option (List (Option WireRoute))) →
          Option.getD (o.map (List.map (Option.map (WireRoute.mapExit g)))) [] ≡
            (Option.getD o []).map (Option.map (WireRoute.mapExit g))
        | none => Identity.refl
        | some _ => Identity.refl
      let hroutes : nthD (mapExits g out w).afterBox i [] ≡
          (nthD w.afterBox i []).map (Option.map (WireRoute.mapExit g)) :=
        (Identity.cong (fun o => Option.getD o []) (nthMap _ w.afterBox i)).trans (stepO (nth? w.afterBox i))
      Identity.transport
        (fun rs => (boxStep sem asBool m vals s (nth? w.boxes i)).bind (follow rs) ≡ _)
        hroutes.symm
        (bindFollowMapExit g (nthD w.afterBox i []) (boxStep sem asBool m vals s (nth? w.boxes i)) h)

/-- `StepSim` for `mapExits`. -/
def mapExitsSim (g : Nat → Nat) (out : Boundary Ty) (w : WiringDiagram S) :
    StepSim (Stepped sem asBool w) (Stepped sem asBool (mapExits g out w))
      (fun c x => x ≡ mapExitConfig g c) (fun e e' => e' ≡ mapExitEnd g e) where
  exit c e p _ i :=
    ⟨mapExitEnd g e,
      .exit (Identity.transport (fun x => step sem asBool (mapExits g out w) x ≡ _) i.symm
        (stepMapExit g out w c p)),
      Identity.refl⟩
  next c c' p _ i :=
    ⟨mapExitConfig g c',
      Prelude.Steps.single (Identity.transport (fun x => step sem asBool (mapExits g out w) x ≡ _) i.symm
        (stepMapExit g out w c p)),
      Identity.refl⟩

/-- `Type`-valued run of `mapExits`. -/
def mapExitsRun (g : Nat → Nat) (out : Boundary Ty) (w : WiringDiagram S)
    {v : List (Tagged Val)} {s : State Part} {e : End Val Part}
    (run : DiagRun sem asBool w v s e) :
    DiagRun sem asBool (mapExits g out w) v s (mapExitEnd g e) :=
  let hstart : entryConfig (mapExits g out w) 0 v s ≡ some (mapExitConfig g run.1) :=
    (Identity.cong (routeConfig v s) (nthMap (Option.map (WireRoute.mapExit g)) w.entry 0)).trans
      (routeConfigMapExit g v s (nth? w.entry 0) run.2.1)
  let found := (mapExitsSim (sem := sem) (asBool := asBool) g out w).run run.2.2
    (mapExitConfig g run.1) Identity.refl
  ⟨mapExitConfig g run.1, hstart,
    Identity.transport (fun e' => Run sem asBool (mapExits g out w) (mapExitConfig g run.1) e')
      found.2.2 found.2.1⟩

private def followShift (offset : Nat) (routes : List (Option WireRoute)) :
    (out : BoxEnd Val Part) → {r : End Val Part ⊕ Config Val Part} →
      follow routes out ≡ some r →
      follow (routes.map (Option.map (WireRoute.shift offset))) out ≡
        some (Sum.map id (shiftConfig offset) r)
  | none, _, h => Identity.cong (Option.map (Sum.map id (shiftConfig offset))) h
  | some out, _, h =>
      let ⟨_, hc, hr⟩ := optionMapSome (routeConfig out.2.1 out.2.2 (nth? routes out.1)) h
      (Identity.cong (fun o => (routeConfig out.2.1 out.2.2 o).map Sum.inr)
          (nthMap (Option.map (WireRoute.shift offset)) routes out.1)).trans
        ((Identity.cong (Option.map Sum.inr) (routeConfigShift offset out.2.1 out.2.2 (nth? routes out.1) hc)).trans
          (Identity.cong (fun x => some (Sum.map id (shiftConfig offset) x)) hr))

private def bindFollowShift (offset : Nat) (routes : List (Option WireRoute)) :
    (x : Option (BoxEnd Val Part)) → {r : End Val Part ⊕ Config Val Part} →
      x.bind (follow routes) ≡ some r →
      x.bind (follow (routes.map (Option.map (WireRoute.shift offset)))) ≡
        some (Sum.map id (shiftConfig offset) r)
  | none, _, h => (Identity.noneNotSome h).elim
  | some out, _, h => followShift offset routes out h

private def stepSeqRight (r₂ : WireRoute) (w₁ w₂ : WiringDiagram S) (ha : w₁.Aligned) :
    (c : Config Val Part) → {r : End Val Part ⊕ Config Val Part} →
      step sem asBool w₂ c ≡ some r →
      step sem asBool (seqWith r₂ w₁ w₂) (shiftConfig w₁.boxes.length c) ≡
        some (Sum.map id (shiftConfig w₁.boxes.length) r)
  | ⟨.exit _, _, _⟩, _, h => Identity.cong (Option.map (Sum.map id (shiftConfig w₁.boxes.length))) h
  | ⟨.box i m _, vals, s⟩, _, h =>
      let hbox : nth? (seqWith r₂ w₁ w₂).boxes (i + w₁.boxes.length) ≡ nth? w₂.boxes i :=
        nthAppendRight' w₁.boxes w₂.boxes i
      let leftAfter := w₁.afterBox.map (fun rs => rs.map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ)))
      let rightAfter := w₂.afterBox.map (fun rs => rs.map (Option.map (WireRoute.shift w₁.boxes.length)))
      let hlenEq : leftAfter.length ≡ w₁.boxes.length :=
        identityOfNatEq _ _ ((length_map_eq _ w₁.afterBox).trans ha)
      let haftOpt : nth? (seqWith r₂ w₁ w₂).afterBox (i + w₁.boxes.length) ≡
          (nth? w₂.afterBox i).map (List.map (Option.map (WireRoute.shift w₁.boxes.length))) :=
        (Identity.transport
          (fun n => nth? (leftAfter ++ rightAfter) (i + n) ≡ nth? rightAfter i)
          hlenEq
          (nthAppendRight' leftAfter rightAfter i)).trans
          (nthMap _ w₂.afterBox i)
      let stepO : (o : Option (List (Option WireRoute))) →
          Option.getD (o.map (List.map (Option.map (WireRoute.shift w₁.boxes.length)))) [] ≡
            (Option.getD o []).map (Option.map (WireRoute.shift w₁.boxes.length))
        | none => Identity.refl
        | some _ => Identity.refl
      let haft : nthD (seqWith r₂ w₁ w₂).afterBox (i + w₁.boxes.length) [] ≡
          (nthD w₂.afterBox i []).map (Option.map (WireRoute.shift w₁.boxes.length)) :=
        (Identity.cong (fun o => Option.getD o []) haftOpt).trans (stepO (nth? w₂.afterBox i))
      Identity.transport
        (fun b => (boxStep sem asBool m vals s b).bind (follow (nthD (seqWith r₂ w₁ w₂).afterBox (i + w₁.boxes.length) [])) ≡ _)
        hbox.symm
        (Identity.transport
          (fun rs => (boxStep sem asBool m vals s (nth? w₂.boxes i)).bind (follow rs) ≡ _)
          haft.symm
          (bindFollowShift w₁.boxes.length (nthD w₂.afterBox i [])
            (boxStep sem asBool m vals s (nth? w₂.boxes i)) h))

/-- `StepSim` embedding the right diagram `w₂` into `seqWith r₂ w₁ w₂`. -/
def seqRightSim (r₂ : WireRoute) (w₁ w₂ : WiringDiagram S) (ha : w₁.Aligned) :
    StepSim (Stepped sem asBool w₂) (Stepped sem asBool (seqWith r₂ w₁ w₂))
      (fun c x => x ≡ shiftConfig w₁.boxes.length c) (fun e e' => e' ≡ e) where
  exit c e p _ i :=
    ⟨e,
      .exit (Identity.transport (fun x => step sem asBool (seqWith r₂ w₁ w₂) x ≡ _) i.symm
        (stepSeqRight r₂ w₁ w₂ ha c p)),
      Identity.refl⟩
  next c c' p _ i :=
    ⟨shiftConfig w₁.boxes.length c',
      Prelude.Steps.single (Identity.transport (fun x => step sem asBool (seqWith r₂ w₁ w₂) x ≡ _) i.symm
        (stepSeqRight r₂ w₁ w₂ ha c p)),
      Identity.refl⟩

/-- Configuration relation for `WireRoute.redirect next g`. -/
def RedirectConfig (next : WireRoute) (g : Nat → Nat) (c x : Config Val Part) : Type :=
  match c.dest with
  | .exit 0 => routeConfig c.vals c.state (some (some next)) ≡ some x
  | .exit (k + 1) => x ≡ ⟨.exit (g k), c.vals, c.state⟩
  | .box _ _ _ => x ≡ c

private def RouteValsRedirectT {α : Type} (next : WireRoute) (g : Nat → Nat)
    (r : WireRoute) (vals vs : List α) : Dest → Type
  | .exit 0 =>
      (d' : Dest) → (vs' : List α) → routeVals next vs ≡ some (d', vs') →
        routeVals (WireRoute.redirect next g r) vals ≡ some (d', vs')
  | .exit (k + 1) => routeVals (WireRoute.redirect next g r) vals ≡ some (.exit (g k), vs)
  | .box i m c => routeVals (WireRoute.redirect next g r) vals ≡ some (.box i m c, vs)

private def routeValsRedirect {α : Type} (next : WireRoute) (g : Nat → Nat)
    {r : WireRoute} {vals vs : List α} {d : Dest}
    (hr : routeVals r vals ≡ some (d, vs)) :
    RouteValsRedirectT next g r vals vs d :=
  let ⟨hd, hp⟩ := pullOfRouteVals hr
  let redirOf : Dest → WireRoute
    | .exit 0 => ⟨next.dest, next.portSrc.map fun j => nthD r.portSrc j 0⟩
    | .exit (c + 1) => ⟨.exit (g c), r.portSrc⟩
    | .box i m c => ⟨.box i m c, r.portSrc⟩
  let step : (d₀ : Dest) → r.dest ≡ d₀ → RouteValsRedirectT next g r vals vs d₀
    | .exit 0, h0 => fun d' vs' hnext =>
        let ⟨hd', hp'⟩ := pullOfRouteVals hnext
        let hredir : WireRoute.redirect next g r ≡ ⟨next.dest, next.portSrc.map fun j => nthD r.portSrc j 0⟩ :=
          Identity.cong redirOf h0
        Identity.transport (fun rt => routeVals rt vals ≡ some (d', vs')) hredir.symm
          (Identity.transport
            (fun dd => routeVals ⟨next.dest, next.portSrc.map fun j => nthD r.portSrc j 0⟩ vals ≡ some (dd, vs'))
            hd'
            (routeValsOfPull ⟨next.dest, next.portSrc.map fun j => nthD r.portSrc j 0⟩ (pullPortsCompose hp hp')))
    | .exit (k + 1), h0 =>
        let hredir : WireRoute.redirect next g r ≡ ⟨.exit (g k), r.portSrc⟩ := Identity.cong redirOf h0
        Identity.transport (fun rt => routeVals rt vals ≡ some (.exit (g k), vs)) hredir.symm
          (routeValsOfPull ⟨.exit (g k), r.portSrc⟩ hp)
    | .box i m c, h0 =>
        let hredir : WireRoute.redirect next g r ≡ ⟨.box i m c, r.portSrc⟩ := Identity.cong redirOf h0
        Identity.transport (fun rt => routeVals rt vals ≡ some (.box i m c, vs)) hredir.symm
          (routeValsOfPull ⟨.box i m c, r.portSrc⟩ hp)
  Identity.transport (RouteValsRedirectT next g r vals vs) hd (step r.dest Identity.refl)

private def routeConfigRedirect (next : WireRoute) (g : Nat → Nat)
    (vals : List (Tagged Val)) (s : State Part)
    (o : Option (Option WireRoute)) {c : Config Val Part}
    (hc : routeConfig vals s o ≡ some c)
    (onExit0 : c.dest ≡ .exit 0 → (x : Config Val Part) × (routeConfig c.vals c.state (some (some next)) ≡ some x)) :
    (x : Config Val Part) ×
      (routeConfig vals s (o.map (Option.map (WireRoute.redirect next g))) ≡ some x) ×
      RedirectConfig next g c x :=
  match o, hc with
  | none, h => (Identity.noneNotSome h).elim
  | some none, h => (Identity.noneNotSome h).elim
  | some (some r), h =>
      let ⟨⟨d, vs⟩, hp, hceq⟩ := optionMapSome (routeVals r vals) h
      let hrv := routeValsRedirect next g hp
      match d, hrv, hceq, onExit0 with
      | .exit 0, hrv, hceq, onExit0 =>
          let ⟨x, hx⟩ := onExit0 (Identity.cong Config.dest hceq.symm)
          let hx' : routeConfig vs s (some (some next)) ≡ some x :=
            Identity.transport (fun cfg => routeConfig cfg.vals cfg.state (some (some next)) ≡ some x)
              hceq.symm hx
          let ⟨⟨d', vs'⟩, hnext, hxeq⟩ := optionMapSome (routeVals next vs) hx'
          let h1 : routeVals (WireRoute.redirect next g r) vals ≡ some (d', vs') := hrv d' vs' hnext
          ⟨x,
            (Identity.cong (Option.map (mkCfg s)) h1).trans (Identity.cong some hxeq),
            Identity.transport (fun cfg => RedirectConfig next g cfg x) hceq hx'⟩
      | .exit (k + 1), hrv, hceq, _ =>
          ⟨⟨.exit (g k), vs, s⟩,
            Identity.cong (Option.map (mkCfg s)) hrv,
            Identity.transport (fun cfg => RedirectConfig next g cfg ⟨.exit (g k), vs, s⟩) hceq
              Identity.refl⟩
      | .box i m k, hrv, hceq, _ =>
          ⟨⟨.box i m k, vs, s⟩,
            Identity.cong (Option.map (mkCfg s)) hrv,
            Identity.transport (fun cfg => RedirectConfig next g cfg ⟨.box i m k, vs, s⟩) hceq
              Identity.refl⟩

/-- Embedding of `w` into `w'` whose routes redirect exit `0` to `next` and exit `k + 1` to `g k`. -/
structure RedirectEmbed (next : WireRoute) (g : Nat → Nat) (w w' : WiringDiagram S) : Type where
  boxes : (i : Nat) → i < w.boxes.length → nth? w'.boxes i ≡ nth? w.boxes i
  after : (i : Nat) → i < w.boxes.length →
    nthD w'.afterBox i [] ≡ (nthD w.afterBox i []).map (Option.map (WireRoute.redirect next g))
  entry0 : nth? w'.entry 0 ≡ (nth? w.entry 0).map (Option.map (WireRoute.redirect next g))

/-- Left-hand embedding of `w₁` into `seqWith r₂ w₁ w₂`. -/
def seqLeftEmbed (r₂ : WireRoute) (w₁ w₂ : WiringDiagram S) (ha : w₁.Aligned) :
    RedirectEmbed (r₂.shift w₁.boxes.length) Nat.succ w₁ (seqWith r₂ w₁ w₂) where
  boxes i hi := nthAppendLeft w₁.boxes w₂.boxes i hi
  after i hi :=
    let hiA : i < w₁.afterBox.length := Identity.transport (fun n => i < n) (identityOfNatEq _ _ ha).symm hi
    let hiM : i < (w₁.afterBox.map (fun rs => rs.map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ)))).length :=
      Identity.transport (fun n => i < n) (identityOfNatEq _ _ (length_map_eq _ w₁.afterBox)).symm hiA
    let hopt : nth? (seqWith r₂ w₁ w₂).afterBox i ≡
        (nth? w₁.afterBox i).map (List.map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ))) :=
      (nthAppendLeft _ _ i hiM).trans (nthMap _ w₁.afterBox i)
    let stepO : (o : Option (List (Option WireRoute))) →
        Option.getD (o.map (List.map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ)))) [] ≡
          (Option.getD o []).map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ))
      | none => Identity.refl
      | some _ => Identity.refl
    (Identity.cong (fun o => Option.getD o []) hopt).trans (stepO (nth? w₁.afterBox i))
  entry0 := nthMap _ w₁.entry 0

/-- Feedback embedding of `w` into `iterateWith r w`. -/
def iterateEmbed (r : WireRoute) (w : WiringDiagram S) :
    RedirectEmbed r id w (iterateWith r w) where
  boxes _ _ := Identity.refl
  after i _ :=
    let stepO : (o : Option (List (Option WireRoute))) →
        Option.getD (o.map (List.map (Option.map (WireRoute.redirect r id)))) [] ≡
          (Option.getD o []).map (Option.map (WireRoute.redirect r id))
      | none => Identity.refl
      | some _ => Identity.refl
    (Identity.cong (fun o => Option.getD o []) (nthMap _ w.afterBox i)).trans (stepO (nth? w.afterBox i))
  entry0 := nthMap _ w.entry 0

private def boxStepLt {m : Nat} {vals : List (Tagged Val)} {s : State Part} {w : WiringDiagram S}
    {i : Nat} {out : BoxEnd Val Part}
    (h : boxStep sem asBool m vals s (nth? w.boxes i) ≡ some out) : i < w.boxes.length :=
  match hn : nth? w.boxes i with
  | none =>
      (Identity.noneNotSome
        (Identity.transport (fun b => boxStep sem asBool m vals s b ≡ some out) (Identity.ofEq hn) h)).elim
  | some _ => nth?_lt_len hn

private def runOfExit {w : WiringDiagram S} {c : Config Val Part} {k : Nat} {e : End Val Part}
    (hd : c.dest ≡ .exit k) : Run sem asBool w c e → e ≡ .inr (k, c.vals, c.state)
  | .exit p =>
      let hstep : step sem asBool w c ≡ some (.inl (.inr (k, c.vals, c.state))) :=
        match c, hd with
        | ⟨_, _, _⟩, hd => Identity.cong (fun d => step sem asBool w ⟨d, _, _⟩) hd
      Identity.inlInject (Identity.someInject (p.symm.trans hstep))
  | .next p _ =>
      let hstep : step sem asBool w c ≡ some (.inl (.inr (k, c.vals, c.state))) :=
        match c, hd with
        | ⟨_, _, _⟩, hd => Identity.cong (fun d => step sem asBool w ⟨d, _, _⟩) hd
      (Identity.inrNotInl (Identity.someInject (p.symm.trans hstep))).elim

/-- Outcome of running a redirected diagram `w'` along a run of `w`. -/
def RedirectEnd (next : WireRoute) (g : Nat → Nat) (w' : WiringDiagram S) (x₀ : Config Val Part) :
    End Val Part → Type
  | .inl h => Run sem asBool w' x₀ (.inl h)
  | .inr (0, vs, s) =>
      (x : Config Val Part) × (routeConfig vs s (some (some next)) ≡ some x) ×
        Prelude.Steps (Stepped sem asBool w').continues x₀ x
  | .inr (k + 1, vs, s) => Run sem asBool w' x₀ (.inr (g k, vs, s))

private def redirectEndCons {next : WireRoute} {g : Nat → Nat} {w' : WiringDiagram S}
    {x₀ x₁ : Config Val Part} (hstep : step sem asBool w' x₀ ≡ some (.inr x₁)) :
    (e : End Val Part) → RedirectEnd (sem := sem) (asBool := asBool) next g w' x₁ e →
      RedirectEnd (sem := sem) (asBool := asBool) next g w' x₀ e
  | .inl _, r => .next hstep r
  | .inr (0, _, _), ⟨x, hx, path⟩ => ⟨x, hx, .cons hstep path⟩
  | .inr (_ + 1, _, _), r => .next hstep r

/-- Transporting a `Run` of `w` across a `RedirectEmbed`. -/
def redirectRun {next : WireRoute} {g : Nat → Nat} {w w' : WiringDiagram S}
    (emb : RedirectEmbed next g w w') :
    {c : Config Val Part} → {e : End Val Part} → (run : Run sem asBool w c e) →
    (∀ {vs s}, e ≡ .inr (0, vs, s) →
      (x : Config Val Part) × (routeConfig vs s (some (some next)) ≡ some x)) →
    (x₀ : Config Val Part) → RedirectConfig next g c x₀ →
    RedirectEnd (sem := sem) (asBool := asBool) next g w' x₀ e
  | ⟨.exit 0, vs, s⟩, _, .exit p, _, x₀, hrel =>
      let heq : (Sum.inr (0, vs, s) : End Val Part) ≡ _ := Identity.inlInject (Identity.someInject p)
      Identity.transport (fun e' => RedirectEnd (sem := sem) (asBool := asBool) next g w' x₀ e') heq
        ⟨x₀, hrel, .refl⟩
  | ⟨.exit (k + 1), vs, s⟩, _, .exit p, _, x₀, hrel =>
      let heq : (Sum.inr (k + 1, vs, s) : End Val Part) ≡ _ := Identity.inlInject (Identity.someInject p)
      Identity.transport (fun e' => RedirectEnd (sem := sem) (asBool := asBool) next g w' x₀ e') heq
        (.exit (Identity.transport (fun x => step sem asBool w' x ≡ some (.inl (.inr (g k, vs, s)))) hrel.symm Identity.refl))
  | ⟨.box i m k, vals, s⟩, _, .exit p, _, x₀, hrel =>
      let ⟨out, hout, hfol⟩ := optionBindSome (boxStep sem asBool m vals s (nth? w.boxes i)) p
      let hi : i < w.boxes.length := boxStepLt hout
      match out, hout, hfol with
      | none, hout, hfol =>
          let heq : (Sum.inl .stop : End Val Part) ≡ _ := Identity.inlInject (Identity.someInject hfol)
          let hstep' : step sem asBool w' ⟨.box i m k, vals, s⟩ ≡ some (.inl (.inl .stop)) :=
            Identity.transport
              (fun b => (boxStep sem asBool m vals s b).bind (follow (nthD w'.afterBox i [])) ≡ some (.inl (.inl .stop)))
              (emb.boxes i hi).symm
              (Identity.cong (fun ob => ob.bind (follow (nthD w'.afterBox i []))) hout)
          Identity.transport (fun e' => RedirectEnd (sem := sem) (asBool := asBool) next g w' x₀ e') heq
            (.exit (Identity.transport (fun x => step sem asBool w' x ≡ _) hrel.symm hstep'))
      | some out', _, hfol =>
          (Identity.inrNotInl
            (optionMapSome (routeConfig out'.2.1 out'.2.2 (nth? (nthD w.afterBox i []) out'.1)) hfol).2.2).elim
  | ⟨.exit _, _, _⟩, _, .next p _, _, _, _ => (Identity.inlNotInr (Identity.someInject p)).elim
  | ⟨.box i m _, vals, s⟩, e, .next p rest, onE0, x₀, hrel =>
      let ⟨out, hout, hfol⟩ := optionBindSome (boxStep sem asBool m vals s (nth? w.boxes i)) p
      let hi : i < w.boxes.length := boxStepLt hout
      match out, hout, hfol with
      | none, _, hfol => (Identity.inlNotInr (Identity.someInject hfol)).elim
      | some out', hout, hfol =>
          let ⟨_, hc1, hceq⟩ := optionMapSome (routeConfig out'.2.1 out'.2.2 (nth? (nthD w.afterBox i []) out'.1)) hfol
          let hc' : routeConfig out'.2.1 out'.2.2 (nth? (nthD w.afterBox i []) out'.1) ≡ some _ :=
            hc1.trans (Identity.cong some (Identity.inrInject hceq))
          let ⟨x₁, hx₁, hrel₁⟩ := routeConfigRedirect next g out'.2.1 out'.2.2
            (nth? (nthD w.afterBox i []) out'.1) hc'
            (fun hd => onE0 (runOfExit hd rest))
          let hstep' : step sem asBool w' x₀ ≡ some (.inr x₁) :=
            Identity.transport (fun x => step sem asBool w' x ≡ some (.inr x₁)) hrel.symm
              (Identity.transport
                (fun b => (boxStep sem asBool m vals s b).bind (follow (nthD w'.afterBox i [])) ≡ some (.inr x₁))
                (emb.boxes i hi).symm
                (Identity.transport
                  (fun rs => (boxStep sem asBool m vals s (nth? w.boxes i)).bind (follow rs) ≡ some (.inr x₁))
                  (emb.after i hi).symm
                  ((Identity.cong (fun ob => ob.bind (follow ((nthD w.afterBox i []).map (Option.map (WireRoute.redirect next g))))) hout).trans
                    ((Identity.cong (fun o => (routeConfig out'.2.1 out'.2.2 o).map Sum.inr)
                        (nthMap (Option.map (WireRoute.redirect next g)) (nthD w.afterBox i []) out'.1)).trans
                      (Identity.cong (Option.map Sum.inr) hx₁)))))
          redirectEndCons hstep' e (redirectRun emb rest onE0 x₁ hrel₁)

/-- Transporting a `DiagRun` of `w` across a `RedirectEmbed`. -/
def redirectDiagRun {next : WireRoute} {g : Nat → Nat} {w w' : WiringDiagram S}
    (emb : RedirectEmbed next g w w') {v : List (Tagged Val)} {s : State Part} {e : End Val Part}
    (run : DiagRun sem asBool w v s e)
    (onExit0 : ∀ {vs s'}, e ≡ .inr (0, vs, s') →
      (x : Config Val Part) × (routeConfig vs s' (some (some next)) ≡ some x)) :
    (x₀ : Config Val Part) × (entryConfig w' 0 v s ≡ some x₀) ×
      RedirectEnd (sem := sem) (asBool := asBool) next g w' x₀ e :=
  let ⟨x₀, hx₀, hrel₀⟩ := routeConfigRedirect next g v s (nth? w.entry 0) run.2.1
    (fun hd => onExit0 (runOfExit hd run.2.2))
  ⟨x₀, (Identity.cong (routeConfig v s) emb.entry0).trans hx₀,
    redirectRun emb run.2.2 onExit0 x₀ hrel₀⟩

/-- Decomposition of `seq w₁ w₂ ≡ some w`. -/
def seqEqSome {w₁ w₂ w : WiringDiagram S} (h : seq w₁ w₂ ≡ some w) :
    (r₂ : WireRoute) × (nth? w₂.entry 0 ≡ some (some r₂)) × (w ≡ seqWith r₂ w₁ w₂) :=
  let step : (o : Option (Option WireRoute)) → nth? w₂.entry 0 ≡ o →
      (match o with | none => none | some none => none | some (some r₂) => some (seqWith r₂ w₁ w₂)) ≡ some w →
      (r₂ : WireRoute) × (nth? w₂.entry 0 ≡ some (some r₂)) × (w ≡ seqWith r₂ w₁ w₂)
    | none, _, h => (Identity.noneNotSome h).elim
    | some none, _, h => (Identity.noneNotSome h).elim
    | some (some r₂), ho, h => ⟨r₂, ho, (Identity.someInject h).symm⟩
  step (nth? w₂.entry 0) Identity.refl h

/-- `Type`-valued run of `seq w₁ w₂` when `w₁` passes through exit `0` into `w₂`. -/
def seqRunPass {w₁ w₂ w : WiringDiagram S} (hseq : seq w₁ w₂ ≡ some w) (ha : w₁.Aligned)
    {v v₁ : List (Tagged Val)} {s s₁ : State Part} {e₂ : End Val Part}
    (r₁ : DiagRun sem asBool w₁ v s (.inr (0, v₁, s₁)))
    (r₂ : DiagRun sem asBool w₂ v₁ s₁ e₂) :
    DiagRun sem asBool w v s e₂ :=
  let ⟨rt₂, hrt₂, hw⟩ := seqEqSome hseq
  let hnext : routeConfig v₁ s₁ (some (some (rt₂.shift w₁.boxes.length))) ≡ some (shiftConfig w₁.boxes.length r₂.1) :=
    routeConfigShift w₁.boxes.length v₁ s₁ (some (some rt₂))
      (Identity.transport (fun o => routeConfig v₁ s₁ o ≡ some r₂.1) hrt₂ r₂.2.1)
  let onE0 : ∀ {vs s'}, (Sum.inr (0, v₁, s₁) : End Val Part) ≡ .inr (0, vs, s') →
      (x : Config Val Part) × (routeConfig vs s' (some (some (rt₂.shift w₁.boxes.length))) ≡ some x) :=
    fun eq =>
      let eqP : (0, v₁, s₁) ≡ (0, _, _) := Identity.inrInject eq
      let hvs : v₁ ≡ _ := Identity.cong (fun t : Nat × List (Tagged Val) × State Part => t.2.1) eqP
      let hs' : s₁ ≡ _ := Identity.cong (fun t : Nat × List (Tagged Val) × State Part => t.2.2) eqP
      ⟨shiftConfig w₁.boxes.length r₂.1,
        Identity.transport (fun a => routeConfig a _ (some (some (rt₂.shift w₁.boxes.length))) ≡ some _) hvs
          (Identity.transport (fun b => routeConfig v₁ b (some (some (rt₂.shift w₁.boxes.length))) ≡ some _) hs' hnext)⟩
  let ⟨x₀, hx₀, ⟨x₁, hx₁, path⟩⟩ := redirectDiagRun (seqLeftEmbed rt₂ w₁ w₂ ha) r₁ onE0
  let hshiftRun := (seqRightSim (sem := sem) (asBool := asBool) rt₂ w₁ w₂ ha).run r₂.2.2
    (shiftConfig w₁.boxes.length r₂.1) Identity.refl
  let hx1Eq : x₁ ≡ shiftConfig w₁.boxes.length r₂.1 := Identity.someInject (hx₁.symm.trans hnext)
  let run₂ : Run sem asBool (seqWith rt₂ w₁ w₂) x₁ e₂ :=
    Identity.transport (fun x => Run sem asBool (seqWith rt₂ w₁ w₂) x e₂) hx1Eq.symm
      (Identity.transport (fun e' => Run sem asBool (seqWith rt₂ w₁ w₂) (shiftConfig w₁.boxes.length r₂.1) e')
        hshiftRun.2.2 hshiftRun.2.1)
  Identity.transport (fun d => DiagRun sem asBool d v s e₂) hw.symm
    ⟨x₀, hx₀, Loop.afterSteps path run₂⟩

/-- `Type`-valued run of `seq w₁ w₂` when `w₁` stops. -/
def seqRunStop {w₁ w₂ w : WiringDiagram S} (hseq : seq w₁ w₂ ≡ some w) (ha : w₁.Aligned)
    {v : List (Tagged Val)} {s : State Part}
    (r₁ : DiagRun sem asBool w₁ v s (.inl .stop)) :
    DiagRun sem asBool w v s (.inl .stop) :=
  let ⟨rt₂, _, hw⟩ := seqEqSome hseq
  let ⟨x₀, hx₀, run₁⟩ := redirectDiagRun (seqLeftEmbed rt₂ w₁ w₂ ha) r₁
    (fun eq => (Identity.inlNotInr eq).elim)
  Identity.transport (fun d => DiagRun sem asBool d v s (.inl .stop)) hw.symm ⟨x₀, hx₀, run₁⟩

/-- `Type`-valued run of `seq w₁ w₂` when `w₁` leaves on exit `k + 1`. -/
def seqRunExit {w₁ w₂ w : WiringDiagram S} (hseq : seq w₁ w₂ ≡ some w) (ha : w₁.Aligned)
    {v v₁ : List (Tagged Val)} {s s₁ : State Part} {k : Nat}
    (r₁ : DiagRun sem asBool w₁ v s (.inr (k + 1, v₁, s₁))) :
    DiagRun sem asBool w v s (.inr (k + 1, v₁, s₁)) :=
  let ⟨rt₂, _, hw⟩ := seqEqSome hseq
  let ⟨x₀, hx₀, run₁⟩ := redirectDiagRun (seqLeftEmbed rt₂ w₁ w₂ ha) r₁
    (fun eq => nomatch (Identity.cong Prod.fst (Identity.inrInject eq)).toEq)
  Identity.transport (fun d => DiagRun sem asBool d v s (.inr (k + 1, v₁, s₁))) hw.symm ⟨x₀, hx₀, run₁⟩

/-- Decomposition of `iterate w ≡ some l`. -/
def iterateEqSome {w l : WiringDiagram S} (h : iterate w ≡ some l) :
    (r : WireRoute) × (i m c : Nat) × (nth? w.entry 0 ≡ some (some r)) ×
      (r.dest ≡ .box i m c) × (l ≡ iterateWith r w) :=
  let step : (o : Option (Option WireRoute)) → nth? w.entry 0 ≡ o →
      (match o with
        | none => none
        | some none => none
        | some (some r) => match r.dest with | .exit _ => none | .box _ _ _ => some (iterateWith r w)) ≡ some l →
      (r : WireRoute) × (i m c : Nat) × (nth? w.entry 0 ≡ some (some r)) ×
        (r.dest ≡ .box i m c) × (l ≡ iterateWith r w)
    | none, _, h => (Identity.noneNotSome h).elim
    | some none, _, h => (Identity.noneNotSome h).elim
    | some (some r), ho, h =>
        let stepD : (d : Dest) → r.dest ≡ d →
            (match d with | .exit _ => none | .box _ _ _ => some (iterateWith r w)) ≡ some l →
            (r : WireRoute) × (i m c : Nat) × (nth? w.entry 0 ≡ some (some r)) ×
              (r.dest ≡ .box i m c) × (l ≡ iterateWith r w)
          | .exit _, _, h0 => (Identity.noneNotSome h0).elim
          | .box i m c, hd, h0 => ⟨r, i, m, c, ho, hd, (Identity.someInject h0).symm⟩
        stepD r.dest Identity.refl h
  step (nth? w.entry 0) Identity.refl h

private def redirectBoxRoute (next : WireRoute) (g : Nat → Nat) {r : WireRoute} {i m c : Nat}
    (hd : r.dest ≡ .box i m c) : WireRoute.redirect next g r ≡ r :=
  Identity.transport
    (fun d =>
      (match d with
        | .exit 0 => ⟨next.dest, next.portSrc.map fun j => nthD r.portSrc j 0⟩
        | .exit (k + 1) => ⟨.exit (g k), r.portSrc⟩
        | .box i m k => ⟨.box i m k, r.portSrc⟩ : WireRoute) ≡ ⟨d, r.portSrc⟩)
    hd.symm Identity.refl

/-- One round of `iterate w`, feeding `Prelude.Loop`. -/
inductive IterRound (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) :
    List (Tagged Val) × State Part →
    End Val Part ⊕ (List (Tagged Val) × State Part) → Type where
  | stop {v : List (Tagged Val)} {s : State Part} :
      DiagRun sem asBool w v s (.inl .stop) →
      IterRound sem asBool w (v, s) (.inl (.inl .stop))
  | done {v v' : List (Tagged Val)} {s s' : State Part} {k : Nat} :
      DiagRun sem asBool w v s (.inr (k + 1, v', s')) →
      IterRound sem asBool w (v, s) (.inl (.inr (k, v', s')))
  | again {v v' : List (Tagged Val)} {s s' : State Part} :
      DiagRun sem asBool w v s (.inr (0, v', s')) →
      IterRound sem asBool w (v, s) (.inr (v', s'))

/-- `Type`-valued run of `iterate w` from a `Prelude.Loop` of `IterRound`. -/
def iterateRun {w l : WiringDiagram S} (hiter : iterate w ≡ some l)
    {v : List (Tagged Val)} {s : State Part} {e : End Val Part}
    (loop : Prelude.Loop (IterRound sem asBool w) (v, s) e) :
    DiagRun sem asBool l v s e :=
  let ⟨r, _, _, _, hr, hd, hl⟩ := iterateEqSome hiter
  let emb := iterateEmbed r w
  let hredir : WireRoute.redirect r id r ≡ r := redirectBoxRoute r id hd
  let hEntry : ∀ (vs : List (Tagged Val)) (st : State Part),
      entryConfig (iterateWith r w) 0 vs st ≡ routeConfig vs st (some (some r)) := fun vs st =>
    (Identity.cong (routeConfig vs st) (emb.entry0.trans (Identity.cong (Option.map (Option.map (WireRoute.redirect r id))) hr))).trans
      (Identity.cong (fun rt => routeConfig vs st (some (some rt))) hredir)
  let go : Prelude.Loop (IterRound sem asBool w) (v, s) e →
      DiagRun sem asBool (iterateWith r w) v s e :=
    Loop.elim
      (R := fun (p : List (Tagged Val) × State Part) (e : End Val Part) =>
        DiagRun sem asBool (iterateWith r w) p.1 p.2 e)
      (fun _ _ round =>
        match round with
        | .stop runW =>
            let ⟨x₀, hx₀, runL⟩ := redirectDiagRun emb runW (fun eq => (Identity.inlNotInr eq).elim)
            ⟨x₀, hx₀, runL⟩
        | .done runW =>
            let ⟨x₀, hx₀, runL⟩ := redirectDiagRun emb runW
              (fun eq => nomatch (Identity.cong Prod.fst (Identity.inrInject eq)).toEq)
            ⟨x₀, hx₀, runL⟩)
      (fun _ nextP _ round ih =>
        match round with
        | .again runW =>
            let nextEntry : routeConfig nextP.1 nextP.2 (some (some r)) ≡ some ih.1 :=
              (hEntry nextP.1 nextP.2).symm.trans ih.2.1
            let onE0 : ∀ {vs st}, (Sum.inr (0, nextP.1, nextP.2) : End Val Part) ≡ .inr (0, vs, st) →
                (x : Config Val Part) × (routeConfig vs st (some (some r)) ≡ some x) :=
              fun eq =>
                let eqP : (0, nextP.1, nextP.2) ≡ (0, _, _) := Identity.inrInject eq
                let hvs : nextP.1 ≡ _ := Identity.cong (fun t : Nat × List (Tagged Val) × State Part => t.2.1) eqP
                let hst : nextP.2 ≡ _ := Identity.cong (fun t : Nat × List (Tagged Val) × State Part => t.2.2) eqP
                ⟨ih.1,
                  Identity.transport (fun a => routeConfig a _ (some (some r)) ≡ some ih.1) hvs
                    (Identity.transport (fun b => routeConfig nextP.1 b (some (some r)) ≡ some ih.1) hst nextEntry)⟩
            let ⟨x₀, hx₀, ⟨x₁, hx₁, path⟩⟩ := redirectDiagRun emb runW onE0
            let hx1Eq : x₁ ≡ ih.1 := Identity.someInject (hx₁.symm.trans nextEntry)
            ⟨x₀, hx₀, Loop.afterSteps path
              (Identity.transport (fun x => Run sem asBool (iterateWith r w) x _) hx1Eq.symm ih.2.2)⟩)
  Identity.transport (fun d => DiagRun sem asBool d v s e) hl.symm (go loop)

/-- Decomposition of `cond boolTy passTys outTys wT wF ≡ some w`. -/
def condEqSome {boolTy : Ty} {passTys outTys : List Ty} {wT wF w : WiringDiagram S}
    (h : cond boolTy passTys outTys wT wF ≡ some w) :
    (w₁ w₂ : WiringDiagram S) × (seq (branch boolTy passTys) wT ≡ some w₁) ×
      (seq (mapExits swapExit [passTys, outTys] w₁) wF ≡ some w₂) ×
      (w ≡ mapExits (fun _ => 0) [outTys] w₂) :=
  let step1 : (o₁ : Option (WiringDiagram S)) → seq (branch boolTy passTys) wT ≡ o₁ →
      (match o₁ with
        | none => none
        | some w₁ => match seq (mapExits swapExit [passTys, outTys] w₁) wF with
          | none => none
          | some w₂ => some (mapExits (fun _ => 0) [outTys] w₂)) ≡ some w →
      (w₁ w₂ : WiringDiagram S) × (seq (branch boolTy passTys) wT ≡ some w₁) ×
        (seq (mapExits swapExit [passTys, outTys] w₁) wF ≡ some w₂) ×
        (w ≡ mapExits (fun _ => 0) [outTys] w₂)
    | none, _, h => (Identity.noneNotSome h).elim
    | some w₁, h₁, h =>
        let step2 : (o₂ : Option (WiringDiagram S)) → seq (mapExits swapExit [passTys, outTys] w₁) wF ≡ o₂ →
            (match o₂ with | none => none | some w₂ => some (mapExits (fun _ => 0) [outTys] w₂)) ≡ some w →
            (w₁ w₂ : WiringDiagram S) × (seq (branch boolTy passTys) wT ≡ some w₁) ×
              (seq (mapExits swapExit [passTys, outTys] w₁) wF ≡ some w₂) ×
              (w ≡ mapExits (fun _ => 0) [outTys] w₂)
          | none, _, h0 => (Identity.noneNotSome h0).elim
          | some w₂, h₂, h0 => ⟨w₁, w₂, h₁, h₂, (Identity.someInject h0).symm⟩
        step2 (seq (mapExits swapExit [passTys, outTys] w₁) wF) Identity.refl h
  step1 (seq (branch boolTy passTys) wT) Identity.refl h

/-- Tag a single-exit outcome as exit `0` of a wiring diagram. -/
def withExit0 : Halt ⊕ (List (Tagged Val) × State Part) → End Val Part
  | .inl h => .inl h
  | .inr (vs, s) => .inr (0, vs, s)

private def mapExitZeroWithExit0 : (e : Halt ⊕ (List (Tagged Val) × State Part)) →
    mapExitEnd (fun _ => 0) (withExit0 e) ≡ withExit0 e
  | .inl _ => Identity.refl
  | .inr _ => Identity.refl

omit [DecidableEq Eff] in
/-- Axiom-free alignment of `wire`. -/
theorem wireAligned (inTys outTys : List Ty) (ps : List Nat) :
    (wire (S := S) inTys outTys ps).Aligned := rfl

omit [DecidableEq Eff] in
/-- Axiom-free alignment of `opBox`. -/
theorem opBoxAligned (o : S.Op) (passTys : List Ty) :
    (opBox o passTys).Aligned := rfl

omit [DecidableEq Eff] in
/-- Axiom-free alignment of `branch`. -/
theorem branchAligned (boolTy : Ty) (passTys : List Ty) :
    (branch (S := S) boolTy passTys).Aligned := rfl

omit [DecidableEq Eff] in
/-- Axiom-free alignment preservation of `mapExits`. -/
theorem mapExitsAligned (g : Nat → Nat) (out : Boundary Ty) {w : WiringDiagram S}
    (h : w.Aligned) : (mapExits g out w).Aligned :=
  (length_map_eq _ w.afterBox).trans h

omit [DecidableEq Eff] in
/-- Axiom-free alignment preservation of `seq`. -/
theorem seqAligned {w₁ w₂ w : WiringDiagram S} (h : seq w₁ w₂ ≡ some w)
    (h₁ : w₁.Aligned) (h₂ : w₂.Aligned) : w.Aligned := by
  have ⟨r₂, _, hw⟩ := seqEqSome h
  cases hw.toEq
  have hl : (w₁.afterBox.map fun rs => rs.map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ))).length =
      w₁.boxes.length := (length_map_eq _ w₁.afterBox).trans h₁
  have hr : (w₂.afterBox.map fun rs => rs.map (Option.map (WireRoute.shift w₁.boxes.length))).length =
      w₂.boxes.length := (length_map_eq _ w₂.afterBox).trans h₂
  exact (length_append_add _ _).trans
    ((congrArg (· + _) hl).trans ((congrArg (_ + ·) hr).trans
      (length_append_add w₁.boxes w₂.boxes).symm))

omit [DecidableEq Eff] in
/-- Axiom-free alignment preservation of `iterate`. -/
theorem iterateAligned {w l : WiringDiagram S} (h : iterate w ≡ some l)
    (hw : w.Aligned) : l.Aligned := by
  have ⟨_, _, _, _, _, _, hl⟩ := iterateEqSome h
  cases hl.toEq
  exact (length_map_eq _ w.afterBox).trans hw

omit [DecidableEq Eff] in
/-- Axiom-free alignment preservation of `cond`. -/
theorem condAligned {boolTy : Ty} {passTys outTys : List Ty} {wT wF w : WiringDiagram S}
    (h : cond boolTy passTys outTys wT wF ≡ some w) (hT : wT.Aligned) (hF : wF.Aligned) :
    w.Aligned := by
  have ⟨_, _, h₁, h₂, hw⟩ := condEqSome h
  cases hw.toEq
  exact mapExitsAligned _ _ (seqAligned h₂ (mapExitsAligned _ _ (seqAligned h₁ (branchAligned _ _) hT)) hF)

/-- `Type`-valued run of `cond`. -/
def condRun {boolTy : Ty} {passTys outTys : List Ty} {wT wF w : WiringDiagram S}
    (hcond : cond boolTy passTys outTys wT wF ≡ some w) (hT : wT.Aligned)
    {pass : List (Tagged Val)} {flag : Tagged Val} {b : Bool} {s : State Part}
    {e : Halt ⊕ (List (Tagged Val) × State Part)}
    (hpass : pass.length ≡ passTys.length) (hbool : asBool flag ≡ some b)
    (harm : DiagRun sem asBool (if b then wT else wF) pass s (withExit0 e)) :
    DiagRun sem asBool w (pass ++ [flag]) s (withExit0 e) :=
  let ⟨w₁, w₂, h₁, h₂, hw⟩ := condEqSome hcond
  have ha₁ : w₁.Aligned := seqAligned h₁ (branchAligned _ _) hT
  have ha₁' : (mapExits swapExit [passTys, outTys] w₁).Aligned := mapExitsAligned _ _ ha₁
  let hbr := branchRun (sem := sem) (asBool := asBool) boolTy passTys s hpass hbool
  let hfin : DiagRun sem asBool (mapExits (fun _ => 0) [outTys] w₂) (pass ++ [flag]) s (withExit0 e) :=
    match b, hbr, harm with
    | true, hbr, harm =>
        let hw₁ := seqRunPass h₁ (branchAligned _ _) hbr harm
        let hw₁' := mapExitsRun swapExit [passTys, outTys] w₁ hw₁
        match e, hw₁' with
        | .inl .stop, hw₁' =>
            mapExitsRun (fun _ => 0) [outTys] w₂ (seqRunStop h₂ ha₁' hw₁')
        | .inl .fault, hw₁' => (runNotFault hw₁'.2.2 Identity.refl).elim
        | .inr (_, _), hw₁' =>
            mapExitsRun (fun _ => 0) [outTys] w₂ (seqRunExit h₂ ha₁' hw₁')
    | false, hbr, harm =>
        let hw₁ := seqRunExit h₁ (branchAligned _ _) hbr
        let hw₁' := mapExitsRun swapExit [passTys, outTys] w₁ hw₁
        let hw₂ := seqRunPass h₂ ha₁' hw₁' harm
        Identity.transport
          (fun e' => DiagRun sem asBool (mapExits (fun _ => 0) [outTys] w₂) (pass ++ [flag]) s e')
          (mapExitZeroWithExit0 e)
          (mapExitsRun (fun _ => 0) [outTys] w₂ hw₂)
  Identity.transport (fun d => DiagRun sem asBool d (pass ++ [flag]) s (withExit0 e)) hw.symm hfin

end WiringDiagram

end Sonatina
