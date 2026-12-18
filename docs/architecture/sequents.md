# The sequent language

A command has **free inputs** and **alternative exits**. Two inputs of the same type can supply different operands. Two exits of the same type can deliver identical payloads to different continuations.

Consider two commands with inputs \([A,A]\) and one exit \([A \otimes A]\). Write κ for that exit.

```text
⟨(x,y) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(y,x) | κ⟩
⟨(y,x) | split (u,v). ⟨(v,u) | κ⟩⟩   ↦   ⟨(x,y) | κ⟩
```

A caller projecting the first field receives y in the first case and x in the second. Both terms ([`Exchange.program`](../../Sonatina/Checks/Sequent.lean)) use `var` for each input. A cover in the first pair determines which occurrence supplies each field. Removing the outer cut must preserve that routing.

## Judgments and rules

A frontend chooses a syntactic signature [`Sig`](../../Sonatina/Sequent.lean). Following [Román and Sobociński’s effectful polygraph](#sources), two families of operation symbols share the same types. Sonatina packages inputs and outputs into types using [`Ty`](../../Sonatina/Sequent.lean).

```text
Base       names of base types
Pure A B   a pure operation from A to B
Eff  A B   a request taking an A with a continuation for replies of type B

Ty Base    ::= base a | 0 | 1 | A ⊗ B | A ⊕ B
```

The signature leaves the choice of values to the interpreter. A [model](#execution-and-verification) interprets a base name a by a type \(V(a)\), zero by the empty type, unit by a singleton, a tensor by a pair and a sum by a tagged alternative. The signature [`Structural`](../../Sonatina/Sequent.lean) has no base names or operation symbols. Its sums and tensors suffice for the [conditional exchange](verification.md#what-does-a-case-require-of-both-arms). The [EVM sharing example](../../SonatinaExamples/Sharing.lean) uses a base type for words and \(1 \oplus 1\) for a flag.

Gentzen order puts inputs first. With signature L, `Command L Γ Δ` reads Γ ⊢ Δ and `Consumer L A Γ Δ` reads Γ | A ⊢ Δ. Each judgment gives a family of terms ([`Pred`](../../Sonatina/Sequent.lean)). Both Γ and the exit interface Δ have type [`Ctx`](../../Sonatina/Sequent.lean) `L.Base`, a list of types.

| Judgment | Meaning |
| --- | --- |
| [`Producer`](../../Sonatina/Sequent.lean) `L A Γ` | Compute an A from Γ using only pure operations. |
| [`Consumer`](../../Sonatina/Sequent.lean) `L A Γ Δ` | Accept an A and continue with Γ available and exits Δ. |
| [`Command`](../../Sonatina/Sequent.lean) `L Γ Δ` | Use Γ. On return, select one occurrence in Δ and deliver a value of its type. |

[Schuster et al., §2.1, Figs. 1–2](#sources) supply the three judgments. Sonatina restricts producers to pure data and operations. It omits μ-abstraction as a value, general data and codata declarations, `cocase`, destructors and consumer arguments. Exits are static occurrences. A `join` binds one local destination. There are no first-class continuations, named labels with `jump`, top-level procedure calls or `new`/`invoke` instructions. Substitution operates on terms outside the grammar.

The same [cover](#how-a-split-routes-occurrences) implements Cartesian co-de Bruijn binding on both sides. [`Sequent.contexts`](../../Sonatina/Sequent.lean) gives the product `PRSA (Ctx L.Base × Ctx L.Base)`. Γ lists exactly the free inputs used by the syntax. Δ lists exactly the free exits it targets. A run may select one exit or never return. Omitting universe levels, the families are

```text
Producer L : Ty L.Base → Ctx L.Base → Type
Consumer L : Ty L.Base → Ctx L.Base → Ctx L.Base → Type
Command L  : Ctx L.Base → Ctx L.Base → Type
```

The formation rules below omit L and write `∗` for proof-relevant separating conjunction over inputs.

```text
var      : Producer A [A]
unit     : Producer 1 []
inl      : Producer A Γ → Producer (A ⊕ B) Γ
inr      : Producer B Γ → Producer (A ⊕ B) Γ
pair     : (Producer A ∗ Producer B) Γ → Producer (A ⊗ B) Γ
prim     : L.Pure A B → Producer A Γ → Producer B Γ

absurd   : Consumer 0 [] []
covar    : Consumer A [] [A]
muTilde  : Command (A :: Γ) Δ → Consumer A Γ Δ
drop     : Command Γ Δ → Consumer A Γ Δ
splitBoth : Command (A :: B :: Γ) Δ → Consumer (A ⊗ B) Γ Δ
splitFst  : Command (A :: Γ) Δ → Consumer (A ⊗ B) Γ Δ
splitSnd  : Command (B :: Γ) Δ → Consumer (A ⊗ B) Γ Δ
caseSum  : Consumer A Γ₁ Δ₁ → Cover Γ₁ Γ₂ Γ → Cover Δ₁ Δ₂ Δ →
           Consumer B Γ₂ Δ₂ → Consumer (A ⊕ B) Γ Δ
loop     : Consumer A Γ (A :: Δ) → Consumer A Γ Δ

cut      : Producer A Γ₁ → Cover Γ₁ Γ₂ Γ → Consumer A Γ₂ Δ → Command Γ Δ
join     : Command Γ₁ (A :: Δ₁) → Cover Γ₁ Γ₂ Γ → Cover Δ₁ Δ₂ Δ →
           Consumer A Γ₂ Δ₂ → Command Γ Δ
perform  : L.Eff A B → Producer A Γ₁ → Cover Γ₁ Γ₂ Γ → Consumer B Γ₂ Δ → Command Γ Δ
```

The pair `var` ↔ `covar` uses one input or one exit respectively. The pair `unit` ↔ [`Consumer.absurd`](../../Sonatina/Sequent.lean) needs neither. A request with an impossible reply and continuation `absurd` has no free exits.

A constant [`Producer.const`](../../Sonatina/Sequent.lean) is `prim c unit` for a symbol `c : L.Pure 1 A`. A producer has no command subterms. For base names in `Type s` and pure operations in `Type p`, it lives in `Type (max s p)`, independently of the levels of effects and semantic values. Only consumers and commands are mutually recursive.

### When do two subterms use the same inputs?

- **Exact supports.** The singleton support of `var` implements [Rouvoet’s](#sources) `Own [A]`. Each pair, cut, join, request and case records whether each input occurs on the left, on the right or on both sides. A term’s support includes all syntactic uses across alternative paths.
- **Sharing.** [`Cover.both`](../../Sonatina/Binding.lean) supplies one occurrence to both children. [`sharedComputed`](../../Sonatina/Checks/Sequent.lean) substitutes a producer whose result is published and returned. Sharing a key grants no extra authority over its cell.
- **Alternative uses.** In `caseSum l w u r`, u covers the exits and w covers the inputs. The arms can use disjoint, overlapping or identical supports on either side. Only the selected arm receives its payload and projected environment. [`Cover.diag`](../../Sonatina/Binding.lean) recovers the common input context of [Schuster et al.’s Data-L rule](#sources) when the arms use the same occurrences.
- **Binding.** `muTilde` keeps the offered value as a fresh input. For a tensor, [`bindPair`](../../Sonatina/Sequent.lean) inspects both input positions. [`Consumer.splitBoth`](../../Sonatina/Sequent.lean) binds the two fields in order. [`Consumer.splitFst`](../../Sonatina/Sequent.lean) and [`Consumer.splitSnd`](../../Sonatina/Sequent.lean) each bind one, even when the fields share a type. If both are absent, [`Consumer.drop`](../../Sonatina/Sequent.lean) ignores the offered value and continues with Γ. Discarding a reply still issues the request. A discarded read ([`PrivateWrite.retained`](../../Sonatina/Checks/PrivateWrite.lean)) can violate ownership even if the final answer agrees.

### How does a join bind an exit?

[`Frontend.covar`](../../Sonatina/Frontend.lean) takes an [`Elem`](../../Prelude/Indexed.lean) witness and places the singleton exit of `covar` at that occurrence ([`cutRetainsExit`](../../Sonatina/Checks/Sequent.lean)). In `join body w u k`, the input cover w records the captures of k. The first exit of the body always targets k. The exit cover u relates the remaining exits of the body and those of k to the outer interface. Suppose each outer exit appears in the body and the outer interface is `[A,A]`. Then three exits in the body carry A.

| Exit selected in `body` | Behavior of the join |
| --- | --- |
| `.here` | Run k on the payload and its projected inputs. |
| `.there .here` | Skip k and forward the payload to the first outer exit. |
| `.there (.there .here)` | Skip k and forward the payload to the second outer exit. |

In [`Join.program`](../../Sonatina/Checks/Sequent.lean), only the handler targets the first outer exit. Only the body targets the second. The exit cover is therefore `right (left nil)`, while the input cover shares a runtime key between the body and handler. Given an owned key, the body stores and publishes unit. On the local exit ([`Join.handles`](../../Sonatina/Checks/Sequent.lean)), the handler overwrites the cell with x and publishes another input y. On the second outer exit ([`Join.bypasses`](../../Sonatina/Checks/Sequent.lean)), the caller receives x, the cell still contains unit and the log has only the first publication. The [private-write pass](verification.md#private-writes) must account for both possibilities.

The scoped builders use [`BiThinned`](../../Sonatina/Binding.lean) with `suppΓ` and `thinΓ` for inputs, `suppΔ` and `thinΔ` for exits, then the term on those supports. [`Sequent.contexts`](../../Sonatina/Sequent.lean) combines the two covers pointwise on `(Γ, Δ)`. [`Frontend.join`](../../Sonatina/Frontend.lean) examines the first constructor of the body's exit thinning. A `keep` binds the local destination, computing a union for each side. A `skip` drops the handler and its private captures in constant time by returning the body with the tail embedding. [`Frontend.loop`](../../Sonatina/Frontend.lean) uses the same test on the back edge. If skipped, it emits a cut that runs the body once.

[`Frontend.renameExits`](../../Sonatina/Frontend.lean) renames exits by composing thinnings. This adds no syntax ([`Builder.embedding`](../../Sonatina/Checks/Frontend.lean)). A [`Route`](../../Sonatina/Sequent.lean) can also adapt payloads or merge exits. [`Command.route`](../../Sonatina/Sequent.lean) and [`Consumer.route`](../../Sonatina/Sequent.lean) propagate it to covariables. [`Route.lift`](../../Sonatina/Sequent.lean) keeps local exits fixed under joins and loops. [`Route.leaf`](../../Sonatina/Sequent.lean) inserts a cut only for a nontrivial payload adapter.

## How a split routes occurrences

[McBride §6](#sources) indexes a single [`Sep`](../../Sonatina/Binding.lean) family by permission to overlap. Sonatina uses [`Split`](../../Sonatina/Binding.lean) (`false`) for exclusive choices such as passive versus active occurrences, and [`Cover`](../../Sonatina/Binding.lean) (`true`) for value use. The same [`Sep.split`](../../Sonatina/Binding.lean) projects environments in both cases. The label algebra adds permutations around this family in [`Bag`](../../Sonatina/Binding/Bag.lean). A cover relates two ordered subsequences to their union Γ. Each position has at least one use. Under [`Cover.overlapping`](../../Sonatina/Binding.lean), separating conjunction ([`PRSA.Star`](../../Prelude/Separation.lean)) expands to

$$
(P \ast Q)(\Gamma) =
\sum_{\Gamma_1,\Gamma_2}\;
\sum_{w:\mathrm{Cover}(\Gamma_1,\Gamma_2,\Gamma)}
P(\Gamma_1)\times Q(\Gamma_2).
$$

At fixed Γ each choice of subcontexts and witness gives a polynomial shape with two positions, one for a P term and one for a Q term. Lean’s constructors store the two children and witness directly. [`Sequent.pair`](../../Sonatina/Sequent.lean) and [`Sequent.cut`](../../Sonatina/Sequent.lean) accept the conjunction and unpack it.

In the opening example the outer cut sends both inputs to the producer. Its pair has two possible covers into singletons.

| Witness at the pair | First occurrence x | Second occurrence y | Pair delivered |
| --- | --- | --- | --- |
| `left (right nil)` | left field | right field | (x,y) |
| `right (left nil)` | right field | left field | (y,x) |

The consumer binds the fields in the order delivered. Its body reverses them, so the two swaps in the second example cancel. With just one input x, `both nil` supplies the pair (x,x). In [`Storage.sharedKeyValue`](../../SonatinaExamples/Checks/Storage.lean) the [EVM compiler](verification.md#what-must-an-instruction-implement) loads x once and duplicates it for the store’s key and value while retaining it for the return.

A [`Thin`](../../Sonatina/Binding.lean) selects an ordered subsequence by keeping or skipping each occurrence. A [`Thinned`](../../Sonatina/Binding.lean) term packages its support, the embedding into an ambient context and the term on that support. [`Thin.select`](../../Sonatina/Binding.lean) projects an ambient environment. [`Thin.coprod`](../../Sonatina/Binding.lean) takes two such embeddings and computes their union, its embedding and a cover. When a child shrinks, [`Cover.thinL`](../../Sonatina/Binding.lean) or [`Cover.thinR`](../../Sonatina/Binding.lean) recomputes the parent support, retaining every occurrence still used by the sibling.

## Execution and verification

A [`Model`](../../Sonatina/Sequent.lean) M interprets acyclic syntax. It supplies a base interpretation `V = M.ValBase`, pure functions `M.pureOp`, a computation type `M.Comp` with `ret` and `bind`, and an implementation `M.effOp` for each request. [`Val`](../../Sonatina/Sequent.lean) interprets types and [`Env`](../../Sonatina/Sequent.lean) supplies one value per input in order. [`ExitVal`](../../Sonatina/Sequent.lean) is a right-nested sum in the value universe. The full evaluator additionally takes [`ElgotModel.iter`](../../Sonatina/Sequent.lean) for feedback. In every lawful Elgot model, [`Command.evalOfAcyclic`](../../Sonatina/Sequent.lean) relates the two evaluators on all acyclic commands, including effectful ones.

```text
ExitVal V []       = PEmpty
ExitVal V (A :: Δ) = Val V A ⊕ ExitVal V Δ

Producer L A Γ     → Env V Γ → Val V A
Consumer L A Γ Δ   → Env V Γ → Val V A → M.Comp (ExitVal V Δ)
Command L Γ Δ      → Env V Γ → M.Comp (ExitVal V Δ)
```

[`Thin.injectExit`](../../Sonatina/Sequent.lean) embeds the selected result into a larger exit sum, dual to input projection. [`Consumer.evalIn`](../../Sonatina/Sequent.lean) and [`Command.evalIn`](../../Sonatina/Sequent.lean) compose this embedding with the left and right projections of each exit cover. A join keeps its local head, extending only the remaining exits of the body. For a single exit, [`ExitVal.inject`](../../Sonatina/Sequent.lean) maps `here` to a left injection and adds a right injection for each `there`. The path of tags identifies the exit without storing a type in the result. For `V : L.Base → Type v`, the sum lives in `Type v` and `Comp` may return a type at an independent level c.

[`Producer.evalVal`](../../Sonatina/Sequent.lean) uses only V and the pure functions. Two models sharing these interpret producers identically by construction. [`LargeSharing.interpret`](../../Sonatina/Checks/Universes.lean) runs one term with two interpretations, one on natural numbers and one on a larger singleton type. At a cut, [`Command.eval`](../../Sonatina/Sequent.lean) uses [`Sep.split`](../../Sonatina/Binding.lean) to obtain \((\rho_p,\rho_k)\) and calls [`Consumer.eval`](../../Sonatina/Sequent.lean) on \(\rho_k\) and the producer’s value. At a join, [`resume`](../../Sonatina/Sequent.lean) binds the computation to a case on the sum. The left injection runs the handler and the right returns the remaining sum.

### How does a loop bind its back edge?

In `cut p w (loop k)`, [`Consumer.loop`](../../Sonatina/Sequent.lean) binds the back edge of k. The cut’s cover w splits the environment between the initializer p and the body k. The initializer runs once. The body accepts the current state of type A and sees the same **captured inputs** on every iteration. Its head exit supplies the next A. All other exits leave the loop. A value used only after the loop can bypass it through the cover of an enclosing join.

For example, [`Iteration.captured`](../../Sonatina/Checks/Iteration.lean) adds 5 three times. The counter and accumulator form the state. The addend 5 stays in the body’s environment. The initializer and body can also share a single input using `both nil`. With input 5, [`Iteration.sharedInput`](../../Sonatina/Checks/Iteration.lean) computes 25 in both the original and unrolled loops.

[`hsubC`](../../Sonatina/Sequent.lean) restricts the substitution along both projections of w and takes the union of the resulting supports. Substituting a decrement into the initializer of a triangular sum changes 5 to 4 once and gives 10 ([`initializedOnce`](../../Sonatina/Checks/Iteration.lean)). Substitution into a captured input can repeat pure work on every iteration. A cut outside the loop can instead bind the result once. Routing adapts each break but leaves the back edge in place. In [`routed`](../../Sonatina/Checks/Iteration.lean) the sum 15 becomes 14 at the second of two word exits.

[`ElgotModel`](../../Sonatina/Sequent.lean) extends a model with iteration. Its step has type `A → Comp (A ⊕ B)`. This matches the head of the exit sum definitionally. [Ghalayini and Krishnaswami](#sources) put the recursive alternative on the right. Sonatina puts it on the left. [`LawfulElgotModel`](../../Sonatina/Sequent.lean) requires congruence, a fixpoint equation, naturality, codiagonal and uniformity under pure state maps. Proposition 5.7 motivates this choice of equations. The Lean proofs use these fields directly and make no claim of a full categorical completeness result.

| Rewrite | What the proof needs |
| --- | --- |
| [`Consumer.loopUnfold`](../../Sonatina/Sequent.lean) | Unfold one step. Only the back edge resumes the loop, keeping its captures ([`peelOpen`](../../Sonatina/Checks/Iteration.lean)). |
| [`Consumer.loopUnroll2`](../../Sonatina/Sequent.lean) | [`Consumer.twice`](../../Sonatina/Sequent.lean) resumes the second copy only on continuation. A phase bit distinguishes the copies in the proof. Uniformity erases it and codiagonal flattens the two levels of iteration. |
| [`Consumer.loopJoin`](../../Sonatina/Sequent.lean) | Moving a handler to one break exit reassociates the input covers. In [`captureHandler`](../../Sonatina/Checks/Iteration.lean) the initializer, body and handler all use one occurrence. Other breaks bypass the handler ([`bypassed`](../../Sonatina/Checks/Iteration.lean)). |
| [`Consumer.loopHoist`](../../Sonatina/Sequent.lean) | Factor a pure substitution into a cut before the loop. [`hoistResult`](../../Sonatina/Checks/Iteration.lean) checks that computing the addend once and recomputing it in the body both give 20. |
| [`Consumer.loopUniform`](../../Sonatina/Sequent.lean) | Initial states must agree under a pure map. Each step must commute with the map on continuations and preserve break results. [`removeScratch`](../../Sonatina/Checks/Iteration.lean) projects away a redundant third word. |
| [`Command.performAbortJoin`](../../Sonatina/Sequent.lean) | An operation returning 0 has no possible reply. Algebraicity moves the handler under the operation, where congruence has no reply cases to check. The operation still runs. The surviving support comes from the left projection of the join cover. |

### Which loop outcomes count?

For a machine with state R and stops E, a finite outcome is either a stop or a result paired with the new state. An empty reply type says the handler cannot resume. The machine determines whether an operation stops with a fault or a clean revert.

- [`ElgotModel.rel`](../../Sonatina/Sequent/Rel.lean) assigns each initial state and outcome a type of finite runs. [`Relational.iter`](../../Sonatina/Sequent/Rel.lean) uses [`Loop`](../../Prelude/Relation.lean) on the pair of loop data and machine state. [`LawfulElgotModel.rel`](../../Sonatina/Sequent/Rel.lean) compares inhabitance for every state and outcome.
- [`ElgotModel.fuel`](../../Sonatina/Sequent/Fuel.lean) computes one path. Each loop round uses one level of depth. Sequential computations may reuse the same budget. [`Fuel.Run`](../../Sonatina/Sequent/Fuel.lean) carries an erased proof that a larger budget preserves every completed outcome. This allows two successful computations to share the larger of their budgets in a bind. Without stability, one could finish only on even budgets and the other only on odd budgets.
- [`Command.relIffFuel`](../../Sonatina/Sequent/Fuel.lean) proves that a finite run exists exactly when some budget returns its outcome. [`LawfulElgotModel.fuel`](../../Sonatina/Sequent/Fuel.lean) uses that existential observation. For an acyclic command [`Command.evalFree_rel`](../../Sonatina/Sequent/Fuel.lean) identifies the outcome with running its free request tree.

The guarded sum [`guarded`](../../Sonatina/Checks/Iteration.lean) checks each addition before continuing. At input 5 the unrolled program returns 15 at depth 3 while the original needs more depth ([`fewerSteps`](../../Sonatina/Checks/Iteration.lean)). A single timeout therefore says little about termination. [`diverges`](../../Sonatina/Checks/Iteration.lean) proves failure at **every** budget for an unconditional back edge. [`noOutcome`](../../Sonatina/Checks/Iteration.lean) rules out every finite outcome. The models cannot distinguish divergent executions by their intermediate traces.

[`Command.localEval`](../../Sonatina/Sequent/Rel.lean) lifts finite runs under [`Machine.Local`](../../Prelude/Container/Frame.lean). [`Loop.frame`](../../Prelude/Container/Frame.lean) threads the same caller frame through the rounds. A return supplies a new whole state, its split and a run delivering the same payload and exit. A stop classified as clean must recur on the whole state, with no state in the stop outcome. A fault on the smaller heap imposes no such obligation. [`rollbackOwned`](../../Sonatina/Checks/LoopFrame.lean) can hide an owned write before revert under this observer. [`faultDiffers`](../../Sonatina/Checks/LoopFrame.lean) refutes the same equation for a write to the caller's slot. This finite-run theorem alone cannot certify the trace of accesses, public events or EVM rollback.

The same run can carry a dependent receipt. Given a proof of [`Command.Verify`](../../Sonatina/Sequent/Verify.lean) and evidence for its machine, [`Command.VerifyIn.run`](../../Sonatina/Sequent/Verify.lean) follows the run to recover the witness for its outcome. With a decreasing natural number at every back edge, [`Command.VerifyIn.total`](../../Sonatina/Sequent/Verify.lean) computes the run and the receipt together. The [verification rules](verification.md#verifying-loops-and-aborts) explain what each back edge must prove and how a caller retains a frame.

### What does a request guarantee?

[`Command.perform`](../../Sonatina/Sequent.lean) supplies the operation, its evaluated argument and a continuation for replies. The request container [`Sequent.Eff`](../../Sonatina/Sequent.lean) takes the base sorts, effect symbols and value family. The same provider works across pure dialects. In a [`LawfulModel`](../../Sonatina/Sequent.lean) the chosen equivalence `M.Rel` respects binding and pointwise agreement of continuations. The monad laws hold up to this equivalence. The algebraicity law [`LawfulModel.effOpBind`](../../Sonatina/Sequent.lean) lets the evaluator move a following bind into every reply continuation.

| Interpretation | Computation | Agreement |
| --- | --- | --- |
| [`LawfulModel.pure`](../../Sonatina/Sequent.lean) | A result, given proof that the signature has no effect symbols | Equality |
| [`LawfulModel.free`](../../Sonatina/Sequent.lean) | A tree with a [`Request`](../../Sonatina/Sequent.lean) at each internal node | [`Free.Agreement`](../../Prelude/Container/Free.lean) matches requests in order, recurses at every possible reply and compares leaves by equality. |

**Acyclic execution factors through the free tree.** [`Model.fold`](../../Sonatina/Sequent.lean) interprets returns with `ret` and requests with `effOp`. Given `ha : d.isAcyclic`, [`Command.evalFree`](../../Sonatina/Sequent.lean) specializes [`Command.evalAcyclic`](../../Sonatina/Sequent.lean) to the free model. With `F = Model.free L M.ValBase M.pureOp`, the fold equation for commands ([`Command.evalFold`](../../Sonatina/Sequent.lean)) gives

```text
M.Rel (M.fold (d.evalAcyclic F ha ρ)) (d.evalAcyclic M.toModel ha ρ)
```

This holds for any lawful M and environment ρ. [`Consumer.evalFold`](../../Sonatina/Sequent.lean) also quantifies over the value offered to the consumer. The free tree retains even the requests whose replies the receiver discards.

To check storage accesses, [`Storage.eval`](../../SonatinaExamples/Storage/Source.lean) builds this tree on the command’s actual calldata inputs. [`Storage.impl`](../../SonatinaExamples/Storage/Source.lean) implements each request as one heap access with a normalized key. [`Storage.translatedRun`](../../SonatinaExamples/Storage/Source.lean) relates running the translated tree on the heap to running the original tree on the storage machine. The [verification rule](verification.md#how-is-a-request-verified) checks the caller’s permissions on the executed path.

The signature [`HeapSig`](../../Sonatina/Sequent/Heap.lean) uses a base type [`Key`](../../Sonatina/Sequent/Heap.lean) interpreted as a natural number. An address may come from a symbol ([`Producer.key`](../../Sonatina/Sequent/Heap.lean)), a free occurrence or a bound value.

| [`HeapEff`](../../Sonatina/Sequent/Heap.lean) | Argument | Reply on success |
| --- | --- | --- |
| `load A` | Key | \(A \oplus 1\). A matching cell gives its value on the left. A different stored type gives unit on the right ([`Cell.read`](../../Sonatina/Sequent/Heap.lean)). |
| `store` | \(\mathrm{Key}\otimes A\) | Unit after replacing the owned cell with the typed value. |
| `publish` | \(A\) | Unit after recording the typed value in the publication log. |

```lean
example (A : Ty HeapSig.Base) : Command HeapSig [.sum A .one] [Key] :=
  .perform (HeapEff.load A) .var (.left .nil) .covar
```

[`Command.lower`](../../Sonatina/Sequent/Heap.lean) evaluates in [`HeapModel`](../../Sonatina/Sequent/Heap.lean) and translates the free tree using [`lowerRequests`](../../Sonatina/Sequent/Heap.lean). [`Command.lowerAgreement`](../../Sonatina/Sequent/Heap.lean) carries free agreement through this translation. A successful exit includes publications in order. An absent key traps in [`Heap.machine`](../../Sonatina/Resources/HeapMachine.lean) with only unit, exposing neither heap nor publication prefix.

### What does a pure caller verify?

Purity is a property of a term. [`Consumer.isPure`](../../Sonatina/Sequent.lean) and [`Command.isPure`](../../Sonatina/Sequent.lean) require every subtree to be free of `perform`, including both arms of a case. A command can satisfy this criterion in a signature containing effects. [`Command.decidePure`](../../Sonatina/Sequent.lean) checks the syntax without interpreting any symbol. [`Regions.pressure`](../../Sonatina/Checks/Sequent.lean) distinguishes purity from being a structural value. For a signature without effect symbols, [`Command.pureOf`](../../Sonatina/Sequent.lean) provides the proof for every command.

[`Command.isAcyclic`](../../Sonatina/Sequent.lean) excludes loops independently of requests. [`Command.decideAcyclic`](../../Sonatina/Sequent.lean) and the purity test distinguish a [pure loop](../../Sonatina/Checks/Iteration.lean) from an [acyclic storage command](../../SonatinaExamples/Checks/Storage.lean). [`Command.straight`](../../Sonatina/Sequent.lean) combines the proofs into [`Command.isStraight`](../../Sonatina/Sequent.lean), whose evidence follows the branches and joins of the command. Both restrictions erase at runtime.

Given `h : d.isStraight`, [`Command.runPure`](../../Sonatina/Sequent.lean) computes the full exit sum from V and the pure functions. [`Command.evalRunPure`](../../Sonatina/Sequent.lean) relates evaluation in M to returning this sum with `M.ret`. [`ExitVal.get`](../../Sonatina/Sequent.lean) extracts the payload for a single exit.

The command interface [`interaction`](../../Sonatina/Sequent.lean) has environments as shapes and exit sums as responses. Following [Aberlé](#sources), a dependent specification ([`DepPoly`](../../Prelude/Container/Section.lean)) S supplies admissions and postconditions. Write \(d \models S\) for [`Evidence`](../../Prelude/Container/Section.lean) of satisfaction.

$$
d \models S
\;:=\;
\prod_{\rho:\mathrm{Env}(V,\Gamma)}
\prod_{a:S.\mathrm{Pre}(\rho)}
S.\mathrm{Post}(\rho,a,\mathrm{runPure}(d,\rho)).
$$

The postcondition may distinguish repeated exit types and depend on the specific admission. At a [pure cut](verification.md#verifying-a-pure-cut), [`Consumer.lens`](../../Sonatina/Sequent.lean) uses the consumer and the original cover to turn a producer’s response into the command’s exit sum. [`Producer.verifyCut`](../../Sonatina/Sequent.lean) combines producer evidence and a verified lens for any exit interface. [`LargeSharing.secondExit`](../../Sonatina/Checks/Universes.lean) requires the second of two exits with the same payload type. The [refill rule](verification.md#refilling-a-command) transports evidence when all admissible environments give the same exit and payload.

## Substitution and cut reduction

A substitution [`HSub`](../../Sonatina/Sequent.lean) `L Γ Θ` partitions Γ into two disjoint lists [following McBride §9](#sources).

```text
parti    : Split pass act Γ
passTrg  : Thin pass Θ
images   : All (fun A => Thinned (Producer L A) Θ) act
```

The passive inputs keep their order in Θ. Each active input has a pure replacement with its own support in Θ. [`HSub.guard`](../../Sonatina/Sequent.lean) returns the original subtree and its thinning as soon as the active list is empty. At a binary node [`HSub.restrict`](../../Sonatina/Sequent.lean) pulls the partition back to each child. The two results determine the new cover by [`Thin.coprod`](../../Sonatina/Binding.lean). All three traversals, [`hsubP`](../../Sonatina/Sequent.lean), [`hsubK`](../../Sonatina/Sequent.lean) and [`hsubC`](../../Sonatina/Sequent.lean), return terms on their exact supports.

At a binder, [`HSub.lift`](../../Sonatina/Sequent.lean) makes one local passive and weakens the images. A two-field binder lifts twice. Its result thinning tells `bindPair` which fields remain, with no transport across an appended context. [`Substitution.underSplit`](../../Sonatina/Checks/HSub.lean) checks the entire resulting syntax with the first field absent.

**Substitution cost counts uses.** For one producer p and substitution s, [`Producer.primCountSubst`](../../Sonatina/Sequent.lean) proves

$$
\mathrm{primCount}(p[s])=\mathrm{primCount}(p)+\mathrm{substCost}(p,s).
$$

[`Producer.substCost`](../../Sonatina/Sequent.lean) counts each replacement’s primitives once per use. Substituting one primitive into (x,x) introduces two primitive occurrences ([`Regions.sharedCost`](../../Sonatina/Checks/Sequent.lean)). A shared input can also occur in both arms of `caseSum`. [`Producer.isVal`](../../Sonatina/Sequent.lean) recognizes structural terms containing no `prim`, excluding even constants. [`Command.reduce`](../../Sonatina/Sequent.lean) uses this test to guard substitution at a root cut.

```text
⟨p     | drop d⟩           ↦   d
⟨inl p | caseSum l w u r⟩  ↦   ⟨p | l⟩
⟨inr q | caseSum l w u r⟩  ↦   ⟨q | r⟩
⟨p     | muTilde x. d⟩     ↦   d[p/x]        when isVal p
⟨(p,q) | splitBoth (x,y). d⟩  ↦  d[p/x, q/y]  when isVal p and isVal q
⟨(p,q) | splitFst x. d⟩       ↦  d[p/x]       when isVal p
⟨(p,q) | splitSnd y. d⟩       ↦  d[q/y]       when isVal q
```

Reduction returns a doubly thinned command. A discard keeps only the consumer body. In [`dropShared`](../../Sonatina/Checks/Sequent.lean), discarding a pair removes the first input while retaining the second for the body. Each sum rule reconnects the payload to the chosen arm and releases sibling-only inputs and exits ([`selectArms`](../../Sonatina/Checks/Sequent.lean)). The tensor rule supplies only the selected images ([`HSub.ofPair`](../../Sonatina/Sequent.lean), [`HSub.envOfPair`](../../Sonatina/Sequent.lean)). The projections reduce directly to the surviving field, and skipping both fields leaves just the body ([`Substitution.projected`](../../Sonatina/Checks/HSub.lean)). [`Regions.guarded`](../../Sonatina/Checks/Sequent.lean) checks the guard against duplicating primitive work. [`Substitution.deadPrimitive`](../../Sonatina/Checks/HSub.lean) verifies both projections even when the discarded field is a primitive. A request stops reduction. At a join the reducer descends into the body, and at a loop it descends into the step. Losing the last reference to the head exit erases the handler and its private inputs and exits ([`deadJoinSound`](../../Sonatina/Checks/Context.lean)), or turns the loop into a single cut ([`deadLoopSound`](../../Sonatina/Checks/Context.lean)).

### Why substitution preserves the answer

Write \(x \simeq_M y\) for `M.Rel x y` in a lawful Elgot model M. For \(s:\mathrm{HSub}(L,\Gamma,\Theta)\), [`HSub.env`](../../Sonatina/Sequent.lean) interprets replacements in an environment for Θ to obtain one for Γ. Restricting the substitution ([`HSub.envRestrict`](../../Sonatina/Sequent.lean)) and interpreting each part gives the same two environments as interpreting first and projecting along the original cover.

[`hsubP_sound`](../../Sonatina/Sequent.lean) gives equality of values. [`hsubK_sound`](../../Sonatina/Sequent.lean) and [`hsubC_sound`](../../Sonatina/Sequent.lean) give agreement of computations. For any command d, let t be `hsubC d s`. For every environment ρ,

$$
\mathrm{eval}_M(d,\mathrm{env}_M(s,\rho)) \simeq_M
\mathrm{eval}_M(t.\mathrm{term},t.\mathrm{thin}.\mathrm{select}(\rho)).
$$

[`Command.reduceSound`](../../Sonatina/Sequent.lean) compares the original behavior with evaluation of the reduced term under `d.reduce.thinΔ` on `d.reduce.thinΓ.select ρ` for every exit interface in a lawful Elgot model. Separately, [`Regions.reduceEffect`](../../Sonatina/Checks/Sequent.lean) computes the second exit and final state of a reduced command using [`Command.evalAcyclic`](../../Sonatina/Sequent.lean) in a state model without iteration. For the opening example Lean checks both input orders ([`Exchange.once`](../../Sonatina/Checks/Sequent.lean), [`Exchange.twice`](../../Sonatina/Checks/Sequent.lean)) and refutes a wrong one ([`Exchange.wrongOrder`](../../Sonatina/Checks/Sequent.lean)). [`hsubK_permits`](../../Sonatina/Sequent.lean) and [`hsubC_permits`](../../Sonatina/Sequent.lean) show that substitution respects restrictions on effects and loops. [`Command.reducePermits`](../../Sonatina/Sequent.lean) preserves the same restrictions across a reduction. Given a pure acyclic source, [`Command.reduceVerified`](../../Sonatina/Sequent/Rel.lean) uses equality of the exact returned exit and payload to transport the dependent postcondition at each admission.

### Rewriting under a binder

A [`Frame`](../../Sonatina/Sequent/Context.lean) remembers the path from a single command or consumer hole to its immediate parent. It stores the unchanged siblings and the actual covers or field binders. A [`Context`](../../Sonatina/Sequent/Context.lean) stacks these steps, indexing both ends by [judgment](../../Sonatina/Sequent/Context.lean) and support. [`Context.plug_comp`](../../Sonatina/Sequent/Context.lean) identifies plugging a composed path with plugging its two parts in succession.

[`Context.plugCongr`](../../Sonatina/Sequent/Context.lean) lifts a law in any lawful Elgot model through all twelve positions. At a command hole the law must hold in every environment. A consumer hole additionally quantifies over every incoming value. For example, [`Triangle.guardCtx`](../../SonatinaExamples/Triangle.lean) wraps a loop in one arm of a guard. [`StorageLoop.finishCtx`](../../SonatinaExamples/StorageLoop/Source.lean) puts the loop before a shared exit handler. Both use the same unrolling law. The [nested check](../../Sonatina/Checks/Context.lean) places rewrites below a case, a request, a join and an open loop.

When the filler uses fewer inputs or exits, [`Context.plugThinned`](../../Sonatina/Sequent/Context.lean) restricts each enclosing cover and reconstructs each binder from the remaining uses. Losing the bound input can turn a binder into a drop ([`Contexts.underJoin`](../../Sonatina/Checks/Context.lean)) or a two-field split into a projection ([`Contexts.project`](../../Sonatina/Checks/Context.lean)). Losing a bound exit drops an unreferenced handler ([`rejoin_sound`](../../Sonatina/Sequent.lean)) or removes the loop binder so the body runs once ([`reloop_sound`](../../Sonatina/Sequent.lean)). [`Context.plugThinnedCongr`](../../Sonatina/Sequent/Context.lean) compares the new root on the selected environment and re-embedded exits with the old root on the full environment. [`Contexts.reduce`](../../Sonatina/Checks/Context.lean) applies this directly to cut reduction.

## Rewriting joins

These laws hold in every lawful Elgot model at every environment. The equations suppress input and exit covers. The bypass equation describes scoped composition when the body’s embedding skips the handler.

```text
join ⟨p | here⟩ k         ≈ ⟨p | k⟩
join ⟨p | there i⟩ k      ≈ ⟨p | i⟩ on the body support
join ⟨p | case l r⟩ k     ≈ ⟨p | case (follow l k) (follow r k)⟩
join (join d k₁) k₂       ≈ join (route d pack) (cascade k₁ k₂)
```

- [`Command.joinBeta`](../../Sonatina/Sequent.lean) feeds p directly to k using their original cover ([`Join.resume`](../../Sonatina/Checks/Sequent.lean)).
- [`Command.joinBypass`](../../Sonatina/Sequent.lean) removes a skipped handler. [`Cover.thinLeft`](../../Sonatina/Binding.lean) retains just the body’s inputs, including any shared with the skipped handler ([`Regions.bypass`](../../Sonatina/Checks/Sequent.lean)).
- [`Command.joinCase`](../../Sonatina/Sequent.lean) distributes k when both arms target it. [`Consumer.followWith`](../../Sonatina/Sequent.lean) binds the head exit of each arm. [`distributeHandler`](../../Sonatina/Checks/Sequent.lean) checks an asymmetric case in which only one arm shares an input with k.

[`Command.joinAssoc`](../../Sonatina/Sequent.lean) requires both input reassociation and exit routing. The body d has exits `A :: B :: Δ`. The first handler k₁ accepts A and may exit through `B :: Δ`. The second accepts B and has exits Δ. [`Route.pack`](../../Sonatina/Sequent.lean) combines the two local exits into a sum. [`Consumer.cascade`](../../Sonatina/Sequent.lean) dispatches the result.

| Exit from d | Path after reassociation |
| --- | --- |
| `.here` | Run k₁, following it with k₂ on its B exit. |
| `.there .here` | Project just k₂’s inputs and enter it directly. |
| `.there (.there i)` | Forward to i in Δ, bypassing both handlers. |

The middle path explains why nesting k₂ inside k₁ alone would lose a destination. In [`Join.reassociate`](../../Sonatina/Checks/Sequent.lean) the two handlers reserve separate key occurrences. [`Join.directJump`](../../Sonatina/Checks/Sequent.lean) allows an absent first key when the second exists. Both programs reach the second handler without touching the first key. More generally, [`Command.evalRoute`](../../Sonatina/Sequent.lean) and [`Consumer.evalRoute`](../../Sonatina/Sequent.lean) show that routing the syntax agrees with routing its result.

### Recovering shared computations

[Lawrence’s Figure 5.6](#sources) distinguishes two reasons to share code. Both alternatives have the same history up to h and the same future from f onward.

```text
if p then f(g(h(x))) else f(g′(h(x)))

u = h(x)
v = if p then g(u) else g′(u)
return f(v)
```

[`Sharing56.figure56`](../../Sonatina/Checks/Sequent.lean) proves the two organizations agree for arbitrary unary pure symbols of the same type. It uses three steps.

1. [`Command.tailPeel`](../../Sonatina/Sequent.lean) exposes each outer f as a join handler.
2. [`Command.factorJoin`](../../Sonatina/Sequent.lean) factors that common continuation out of the case.
3. [`Command.cutCase`](../../Sonatina/Sequent.lean) moves h before the case. In the other direction, [`Consumer.sinkPure`](../../Sonatina/Sequent.lean) places h in each arm.

Each case arm has its own support. [`Command.factorJoin`](../../Sonatina/Sequent.lean) reads [`Command.joinCase`](../../Sonatina/Sequent.lean) backwards, including when the handler shares an input with just one arm ([`CaseSupport.factor`](../../Sonatina/Checks/Sequent.lean)). The head occurrence in the arm cover determines where to sink a cut. A shared head sends the producer to both arms. [`Command.cutCaseLeft`](../../Sonatina/Sequent.lean) and [`Command.cutCaseRight`](../../Sonatina/Sequent.lean) send it only to the arm using that head ([`CaseSupport.leftOnly`](../../Sonatina/Checks/Sequent.lean), [`CaseSupport.rightOnly`](../../Sonatina/Checks/Sequent.lean)).

[`Regions.arithmetic`](../../Sonatina/Checks/Sequent.lean) instantiates the two paths with different arithmetic. Both forms execute h and f once on a given path. Sharing changes how many times those operations appear in the program. The [EVM lowering](verification.md#lowering-pure-sequents-to-typed-bytecode) compiles the four combinations under one calling convention. Their [different costs](../../ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) make the choice of objective observable in the selected code. Discovering such alternatives under a bounded search remains a [separate experiment](../../ROADMAP.md#3-test-the-sequentialization-hypothesis).

Three other laws let a pass change the boundaries of a computation.

- [`Command.anfPeel`](../../Sonatina/Sequent.lean) exposes a substituted producer as a cut with a named input. The equation applies even when the guarded reducer declines to inline the producer.
- [`Command.cutDrop`](../../Sonatina/Sequent.lean) removes a discarded producer and evaluates the remaining command on the inputs selected by [`Cover.thinRight`](../../Sonatina/Binding.lean). It applies to pure primitives. Removing a request requires a separate [observational argument](verification.md#private-writes).
- [`Command.caseComm`](../../Sonatina/Sequent.lean) exchanges two pure discriminants, even when they share an input ([`Regions.sameTest`](../../Sonatina/Checks/Sequent.lean)). [`Sep.swapOuter`](../../Sonatina/Binding.lean) and [`Sep.splitSwapOuter`](../../Sonatina/Binding.lean) preserve both operand environments and the remaining inputs. [`Consumer.turn`](../../Sonatina/Sequent.lean) restores the payload order at each arm. [`Regions.gamma`](../../Sonatina/Checks/Sequent.lean) distinguishes all four destinations and both payloads.

### Which effects may exchange order?

A cover can show that neither operation needs the other’s reply to compute its argument. The addresses may still alias. [`LawfulModel.Commutes`](../../Sonatina/Sequent.lean) asks whether the two operations at their **actual arguments** agree in both orders for every result type and continuation. The continuation receives the replies in logical order in both runs.

Given this premise, [`Command.performComm`](../../Sonatina/Sequent.lean) exchanges the operand covers. [`ReplyBody`](../../Sonatina/Sequent.lean) distinguishes four continuations according to which replies they use. When both are live, [`Command.permuteInputs`](../../Sonatina/Sequent.lean) pushes their exchange through the covers via [`Bag.push`](../../Sonatina/Binding/Bag.lean), retaining exact support. [`Command.permute`](../../Sonatina/Sequent.lean) also accepts an exit permutation, routing each unchanged payload to a bare covariable. [`LargeSharing.sharedCommute`](../../Sonatina/Checks/Universes.lean) routes the same input to both requests. In a two-region state model, [`Regions.schedule`](../../Sonatina/Checks/Sequent.lean) exchanges the right location first, returns the old values left to right and installs the new values in their respective locations. [`Regions.alias`](../../Sonatina/Checks/Sequent.lean) refutes commutation for two distinct writes to the same location.

[`Regions.fold`](../../Sonatina/Checks/Sequent.lean) recovers this state result by interpreting the reordered free tree. The free trees record different first requests ([`Regions.traceOrder`](../../Sonatina/Checks/Sequent.lean)). The [frame check](verification.md#private-writes) must still exclude unauthorized accesses at every intermediate request.

## Engineering limits and proof obligations

Each pair, cut, join, case and request stores one routing choice per free input. Cases and joins also store one per free exit. [`HSub.identity`](../../Sonatina/Sequent.lean) builds one partition and one thinning in linear time. Applying this prepared substitution takes constant time ([`Substitution.passive`](../../Sonatina/Checks/HSub.lean)). With active replacements, cost depends on the widths of the supports visited, the images weakened under binders and the output syntax. A chain with growing live support can itself contain quadratically many cover entries. See the [substitution probes](../../ROADMAP.md#1-compose-verified-ir-terms).

The [measured exchange pass](verification.md#cost-of-the-exchange-pass) avoids simultaneous substitution and shares the skipped arm. [`Producer.stackDepth`](../../Sonatina/Sequent.lean) estimates expression pressure using one abstract slot per subtree result and free choice of evaluation order. A target stack bound still needs operand widths, placement and instruction semantics.

The following constraints guide future extensions.

- **Loops.** The EVM lowering [`Lower.iterate`](../../Backend/Evm/Lower/Requests.lean) keeps captured inputs beneath the changing state. [Kondyrev and Spivak’s bypass construction](#sources) motivates a graphical interpretation of the back edge and its bypasses in \(\mathrm{Int}(\mathrm{Poly}_\star)\). Establishing the correspondence remains open.
- **Independence.** A separate algebra of effect grades could summarize regions and access modes. Its independence judgments must imply `Commutes` for the admitted operands and model. [Lawrence, Appendix B.6](#sources) warns that even distinct addresses can give different results when protection faults are observable.
- **Checked arithmetic.** The [guarded sum](../../Sonatina/Checks/Iteration.lean) uses a total pure addition with a sum result and an explicit failure branch, following [Lawrence, Appendix B.7](#sources). A trapping implementation must justify when speculation is safe.

## Sources

- Jad Ghalayini and Neel Krishnaswami, [*The Denotational Semantics of SSA*](https://arxiv.org/pdf/2411.09347v2#page=35), arXiv:2411.09347v2 (2024), §5.1 Definitions 5.5–5.6 and Proposition 5.7, §6.1 on state and §6.2 on traces.
- Conor McBride, [*Everybody’s Got To Be Somewhere*](https://arxiv.org/pdf/1807.04085v1#page=6), MSFP 2018, §5 pp. 58–59 on terms with thinnings, §6 pp. 60–61 on covers and relevant pairing, §7 p. 62 on binding and §9 pp. 65–66 on hereditary substitution.
- A. J. Rouvoet, [*Correct by Construction Language Implementations*](https://doi.org/10.4233/uuid:f0312839-3444-41ee-9313-b07b21b59c11), TU Delft dissertation (2021), §4.2 pp. 72–74, §4.4 pp. 79–80 and §4.5 pp. 82–86 on co-de Bruijn syntax, predicates and environment splitting.
- Schuster, Müller, Ostermann and Brachthäuser, [*Compiling Classical Sequent Calculus to Stock Hardware: The Duality of Compilation*](https://pl.cs.uni-tuebingen.de/publications/schuster25compiling.pdf#page=6), OOPSLA 2025, extended report §2.1 Figs. 1–2 and §§2.2.1–2.2.2 on judgments, case contexts and principal cuts.
- Mario Román and Pawel Sobociński, [*String Diagrams for Premonoidal Categories*](https://doi.org/10.46298/LMCS-21(2:9)2025), LMCS 21(2), 2025, Definitions 3.1 and 3.7–3.8. Sonatina adapts the two families of generators with common objects, encoding arities by types and sequencing requests by continuations.
- C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/abs/2604.01303v1), arXiv:2604.01303v1 (2026), §5.1 Definition 5.1 on evidence-dependent postconditions.
- Alan C. Lawrence, [*Optimizing compilation with the Value State Dependence Graph*](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=100), University of Cambridge Computer Laboratory, UCAM-CL-TR-705 (2007), Fig. 5.6 on reuse and tail sharing, [Appendices B.6–B.7](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-705.pdf#page=174) on state dependencies and exception tests.
- Grigory Kondyrev and David I. Spivak, [*The compact double category Int(Poly★) models control flow and data transformations*](https://arxiv.org/pdf/2509.05462v2#page=23), arXiv:2509.05462v2 (2026), §3.4, Definition 3.12, Lemma 3.13, equation (29) and Example 3.14 on retaining data across a box without changing its native interface.
