import Backend.Evm.Lower.Exits

set_option autoImplicit false
universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

set_option backward.match.sparseCases false in
def worst : Option Nat → Option Nat → Option Nat
  | some a, some b => some (Nat.max a b)
  | _, _ => none

theorem skipBound {x y : Option Nat} {g : Nat}
    (l : Within x g) : Within (plus x y) g := by
  cases x <;> cases y <;> first | exact True.intro | exact Nat.le_trans l (Nat.le_add_right _ _)

theorem worstLeft {x y : Option Nat} {g : Nat}
    (l : Within x g) : Within (worst x y) g := by
  cases x <;> cases y <;> try exact True.intro
  rename_i a b
  change g ≤ if a ≤ b then b else a
  split
  · exact Nat.le_trans l (by assumption)
  · exact l

theorem worstRight {x y : Option Nat} {g : Nat}
    (l : Within y g) : Within (worst x y) g := by
  cases x <;> cases y <;> try exact True.intro
  rename_i a b
  change g ≤ if a ≤ b then b else a
  split
  · exact l
  · exact Nat.le_trans l (Nat.le_of_not_le (by assumption))

inductive Result where
  | ret (data : Bytes)
  | jump (dest : Nat) (stack : List Nat)
  | abort (data : Bytes)
  | resume (addr : Nat) (stack : List Nat)

def Finishes (cd : CallData) (code : List Opcode) (allowed : Access → Prop) (m : Machine)
    (bound : Option Nat) (r : Result) (final : World) : Prop :=
  ∃ g, Within bound g ∧ match r with
    | .ret x => Machine.EndsIn cd code allowed m g (.returned x final.storage final.logs final.transient final.snapshot)
    | .jump k xs => Machine.ReachesIn cd code allowed m g ⟨k, xs, final⟩
    | .abort data => Machine.EndsIn cd code allowed m g (.reverted data)
    | .resume addr xs => ∀ k, jumpTarget code addr = some k →
        Machine.ReachesIn cd code allowed m g ⟨k, xs, final⟩

variable {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t : List Nat} {r : Result}

theorem Finishes.step {w t : World} {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
    {pc mid g : Nat} {s l : List Nat} {b cost : Option Nat} {r : Result}
    (run : Machine.ReachesIn cd code allowed ⟨pc,s,w⟩ g ⟨mid,l,t⟩) (le : Within cost g)
    (next : Finishes cd code allowed ⟨mid,l,t⟩ b r dst) :
    Finishes cd code allowed ⟨pc,s,w⟩ (plus cost b) r dst := by
  cases r <;> obtain ⟨a, bound, last⟩ := next <;> refine ⟨_,addBound le bound,?_⟩
  · exact run.ends last
  · exact run.trans last
  · exact run.ends last
  · exact fun k hit => run.trans (last k hit)

theorem Finishes.prepend
    (path : Machine.ReachesIn cd code allowed ⟨pc,s,st⟩ g ⟨stop,t,midSt⟩)
    (done : Finishes cd code allowed ⟨stop,t,midSt⟩ b r dst) :
    Finishes cd code allowed ⟨pc,s,st⟩ (plus (some g) b) r dst :=
  Finishes.step path (Nat.le_refl _) done

theorem Finishes.weaken {a : Option Nat} {state : Machine}
    (done : Finishes cd code allowed state b r dst) (le : ∀ {g}, Within b g → Within a g) :
    Finishes cd code allowed state a r dst := by
  obtain ⟨g, h, run⟩ := done
  exact ⟨g, le h, run⟩

theorem Finishes.mono {state : Machine} {more : Access → Prop}
    (done : Finishes cd code allowed state b r dst) (incl : ∀ j, allowed j → more j) :
    Finishes cd code more state b r dst := by
  cases r <;> obtain ⟨g, h, run⟩ := done <;> refine ⟨g, h, ?_⟩
  · exact run.mono incl
  · exact run.mono incl
  · exact run.mono incl
  · exact fun k hit => (run k hit).mono incl

variable {ps ls js : List Nat} {adj : Bool}

/-- Only an adjacent block can return by falling into its first label.
The type of that port fixes the post-height without a dynamic comparison. -/
structure Block (n : Nat) (ps : List Nat) (adj : Bool) where
  support : List Nat
  live : Thin support ps
  fall : Bool
  adjacent : fall = true → adj = true
  body : Fragment n (if fall then ps.head? else none) ⟨[], support⟩
  gas : Option Nat

def Block.falls (x : Block n ps adj) := if x.fall then ps.head? else none

theorem Block.closedFall (x : Block n ps false) : x.falls = none := by
  unfold falls
  rw [if_neg (fun e => nomatch x.adjacent e)]

def Block.halt (f : Fragment n none ⟨[],[]⟩) (g : Option Nat) : Block n ps adj :=
  ⟨[],noPorts ps,false,(fun h => nomatch h),f,g⟩

def Block.close (x : Block n ps false) (e : ps = []) : Fragment n none ⟨[],[]⟩ := by
  subst ps
  rcases x with ⟨_,live,fall,ok,f,g⟩
  cases live
  cases fall <;> exact f

theorem Block.closed {x : Block n ps false} {e : ps = []}
    (p : Placed (x.close e) code pc stop ⟨⟩) :
    ∃ a : Labels ps, Placed x.body code pc stop (project x.live a) ∧
      Hits code x.live a ∧ (x.falls ≠ none → firstPC a = stop) := by
  subst ps
  rcases x with ⟨_,live,fall,ok,f,g⟩
  cases live
  cases fall <;> exact ⟨⟨⟩,p,True.intro,fun no => False.elim (no rfl)⟩

def Block.Valid (x : Block n ps adj) (cd : CallData) (allowed : Access → Prop) (s : List Nat)
    (t : Labels ps) (r : Result) (st final : World) : Prop :=
  ∀ {code pc stop}, Placed x.body code pc stop (project x.live t) →
    Hits code x.live t → (x.falls ≠ none → firstPC t = stop) →
    Finishes cd code allowed ⟨pc,s,st⟩ x.gas r final

def Block.before (p : Closed m n) (g : Option Nat) (x : Block n ps adj) : Block m ps adj :=
  ⟨_, x.live, x.fall, x.adjacent, p.before x.body, plus g x.gas⟩

theorem Block.Valid.before {x : Block n ps adj} {p : Closed m n} {a : Labels ps}
    (ok : x.Valid cd allowed t a r st dst) (run : ∀ cd, Runs p cd s t g) :
    (x.before p g).Valid cd allowed s a r st dst := by
    intro code pc stop placed hits adj
    obtain ⟨_,first,next⟩ := placed.before
    exact Finishes.prepend ((run cd st first).mono fun _ no => no.elim) (ok next hits adj)

def Block.stopAt (l : Block n ps false) :
    Fragment n none ⟨[], l.support⟩ :=
  (congrArg (fun b => Fragment n b ⟨[], l.support⟩) l.closedFall) ▸ l.body

theorem Block.unstop {l : Block n ps false} {i : Addresses (l.support)}
    (p : Placed (stopAt l) code pc stop i) : Placed l.body code pc stop i := by
  rcases l with ⟨_,_,f,ok,_,_⟩
  cases f
  · exact p
  · exact False.elim (Bool.noConfusion (ok rfl))

def Block.branch (width : Fin 32) (l : Block n ps false) (r : Block n ps adj) : Block (n+1) ps adj :=
  let u := l.live.coprod r.live
  let test : Fragment (n+1) none ⟨[], n :: l.support⟩ :=
    .seq (.jumpi width) (.parallel .nil (.left (Cover.allRight _))) (stopAt l)
  ⟨_,u.2.1,r.fall,r.adjacent, .block test (.link (.right (Split.allRight _).flip) u.2.2) r.body,
    plus (some 13) (worst l.gas (plus (some 1) r.gas))⟩

theorem Block.hits {l : Block n ps false} {r : Block n ps adj} {w : Fin 32} {a : Labels ps}
    (h : Hits code (branch w l r).live a) : Hits code l.live a ∧ Hits code r.live a :=
  splitHits (i := l.live) (j := r.live) h

theorem Block.paths {l : Block n ps false} {r : Block n ps adj} {w : Fin 32} {a : Labels ps}
    (p : Placed (branch w l r).body code pc stop (project (branch w l r).live a)) :
    ∃ mid dest b, jumpTarget code b = some dest ∧ nth? code dest = some .jumpdest ∧
      Placed (.jumpi (h := n) w) code pc mid (b, ⟨⟩) ∧
      Placed l.body code mid dest (project l.live a) ∧
      Placed r.body code (dest+1) stop (project r.live a) := by
  unfold branch at p
  obtain ⟨dest, b, hit, mark, pair, right⟩ := Placed.link p
  obtain ⟨mid, test, left⟩ := Placed.parallel pair
  refine ⟨mid, dest, b, hit, mark, ?_⟩
  have e := Thin.selectCoprod (F := fun _ => Nat) l.live r.live (addresses a)
  unfold project at test left right
  rw [e] at test left right
  dsimp only [Sep.merge, Sep.split] at test left
  rw [passMerge, passSplit] at test left
  exact ⟨test, unstop left, right⟩

/-- If another arm refers to the handler it needs a JUMPDEST, even when
the last arm falls through. The earlier arm supplies its label import. -/
def link {l j t' : List Nat} {fall : Bool} {b' : Option Nat}
    (body : Fragment n (if fall then some h else none) ⟨[], h :: l⟩) (k : Fragment h b' ⟨[], j⟩)
    (c : Cover l j t') : Fragment n b' ⟨[], t'⟩ :=
  match fall, body with
  | false, x => .block x (.link (.right (Split.allRight _).flip) c) k
  | true, x => .seq x (.link (.right (Split.allRight _).flip) c) (.seq .jumpdest .label k)

theorem linkPaths {l j t' : List Nat} {fall : Bool} {b' : Option Nat} {i : Addresses t'}
    {body : Fragment n (if fall then some h else none) ⟨[], h :: l⟩} {k : Fragment h b' ⟨[], j⟩}
    {c : Cover l j t'} (p : Placed (link body k c) code pc stop i) :
    ∃ mid a, jumpTarget code a = some mid ∧ nth? code mid = some .jumpdest ∧
      Placed body code pc mid (a, (c.split i).1) ∧
      Placed k code (mid+1) stop (c.split i).2 := by
  cases fall
  · obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.link p
    dsimp only [Sep.merge] at left
    rw [passMerge] at left
    exact ⟨mid, b, hit, mark, left, right⟩
  · obtain ⟨mid, b, hit, mark, left, right⟩ := Placed.seqLink p
    dsimp only [Sep.merge] at left
    rw [passMerge] at left
    exact ⟨mid, b, hit, mark, left, right⟩

def Block.bind {fall : Bool} (i : Thin ls ps)
    (body : Fragment n (if fall then some h else none) ⟨[], h :: ls⟩)
    (gas : Option Nat) (k : Block h ps adj) : Block n ps adj :=
  let u := i.coprod k.live
  ⟨_,u.2.1,k.fall,k.adjacent,link (fall := fall) body k.body u.2.2,plus gas (plus (some 1) k.gas)⟩

def Block.inlineAt (i : Thin ls ps) (body : Fragment n (some h) ⟨[], ls⟩)
    (gas : Option Nat) (k : Block h ps adj) : Block n ps adj :=
  let u := i.coprod k.live
  ⟨_,u.2.1,k.fall,k.adjacent,.seq body (.parallel .nil u.2.2) k.body,plus gas k.gas⟩

/-- A link either transfers the entire result stack into the handler, or
passes through the original result (including a revert) unchanged. -/
def Links (x : Block n (h :: ps) true) (k : Block h ps adj) (y : Block n ps adj) : Prop :=
  ∀ {code pc stop} {a : Labels ps}, Placed y.body code pc stop (project y.live a) →
    Hits code y.live a → (y.falls ≠ none → firstPC a = stop) →
    ∃ (b : Nat × Nat) (mid : Nat), Placed x.body code pc mid (project x.live (pushTarget b a)) ∧
      Hits code x.live (pushTarget b a) ∧ (x.falls ≠ none → b.2 = mid) ∧
      (∀ {g}, Within x.gas g → Within y.gas g) ∧
      (∃ start, Placed k.body code start stop (project k.live a) ∧ Hits code k.live a ∧
        (k.falls ≠ none → firstPC a = stop) ∧
        (∀ {s : List Nat}, s.length = h → ∀ cd st allowed,
          ∃ g, Machine.ReachesIn cd code allowed ⟨b.2,s,st⟩ g ⟨start,s,st⟩) ∧
        ∀ {cd allowed st} {s : List Nat} {r dst g}, s.length = h → Within x.gas g →
        Finishes cd code allowed ⟨start,s,st⟩ k.gas r dst →
        ∃ bound, Finishes cd code allowed ⟨b.2,s,st⟩ bound r dst ∧
          ∀ {a}, Within bound a → Within y.gas (g+a))

theorem Block.bindValid {fall : Bool} (i : Thin ls ps)
    {body : Fragment n (if fall then some h else none) ⟨[], h :: ls⟩}
    {gas : Option Nat} {k : Block h ps adj} :
    Links ⟨_,.keep i,fall,fun _ => rfl,body,gas⟩ k
      (bind (fall := fall) i body gas k) := by
  intro code pc stop a p hits adj
  unfold bind at p
  obtain ⟨mid,b,hit,mark,left,right⟩ := linkPaths (fall := fall) p
  unfold project at left right
  rw [Thin.selectCoprod] at left right
  obtain ⟨hl, hr⟩ := splitHits (i := i) (j := k.live) hits
  refine ⟨(b,mid), mid, left, ⟨hit, hl⟩, fun _ => rfl, fun le => skipBound le,
    ⟨_, right, hr, adj, fun len cd st _ =>
      ⟨1,runDest mark (len.symm ▸ right.entry) cd st⟩, ?_⟩⟩
  intro cd allowed st s r dst g len le next
  have step := runDest (allowed := allowed) (s := s) mark (len.symm ▸ right.entry) cd st
  exact ⟨_, Finishes.prepend step next, fun h => addBound le h⟩

theorem Block.inlineValid (i : Thin ls ps)
    {body : Fragment n (some h) ⟨[], ls⟩} {gas : Option Nat} {k : Block h ps adj} :
    Links ⟨_,.skip i,true,fun _ => rfl,body,gas⟩ k (inlineAt i body gas k) := by
  intro code pc stop a p hits adj
  unfold inlineAt at p
  obtain ⟨mid, left, right⟩ := Placed.parallel p
  unfold project at left right
  rw [Thin.selectCoprod] at left right
  obtain ⟨hl, hr⟩ := splitHits (i := i) (j := k.live) hits
  refine ⟨(0,mid), mid, left, hl, fun _ => rfl, fun le => skipBound le,
    ⟨_, right, hr, adj, fun _ _ _ _ => ⟨0,.refl _⟩, ?_⟩⟩
  intro cd allowed st s r dst g _ le next
  exact ⟨_, next, fun h => addBound le h⟩

/-- Reserve a typed label when there is no jump instruction. This can
happen when a zero-result primitive short-circuits its continuation. -/
def reserve (h : Nat) (f : Fragment n b ⟨[],ls⟩) : Fragment n b ⟨[],h :: ls⟩ :=
  .seq (.reserve h) (.parallel .nil (.left (Cover.allRight _))) f

theorem unreserve {f : Fragment n b ⟨[],ls⟩} {a : Nat} {i : Addresses ls}
    (p : Placed (reserve h f) code pc stop (a,i)) : Placed f code pc stop i := by
  obtain ⟨mid,head,rest⟩ := Placed.parallel p
  dsimp only [Sep.split] at head rest
  rw [passSplit] at head rest
  exact head.reserve.symm ▸ rest

def connect (x : Block n (h :: ps) true) (k : Block h ps adj) : {y // Links x k y} := by
  rcases x with ⟨_,i,fall,ok,body,gas⟩
  cases i with
  | keep i => exact ⟨_,Block.bindValid (fall := fall) (body := body) i⟩
  | skip i =>
    cases fall
    · refine ⟨Block.bind (fall := false) i (reserve h body) gas k,?_⟩
      intro code pc stop a p hits adj
      obtain ⟨b,mid,left,hl,_,le,handler⟩ :=
        Block.bindValid (k := k) (gas := gas) (fall := false) (body := reserve h body) i p hits adj
      exact ⟨b,mid,unreserve left,hl.2,fun no => False.elim (no rfl),le,handler⟩
    · exact ⟨_,Block.inlineValid (body := body) i⟩

end Sonatina.Typed.Lower
