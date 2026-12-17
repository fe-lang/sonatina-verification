# What justifies changing a sequent?

A [well-typed term](sequents.md#judgments-and-rules) accounts for every free occurrence. Two such terms can still return different answers. The proof required for a replacement depends on what the caller observes.

## Verifying a pure cut

A cut connects `Producer L A Γ` and `Consumer L A D Δ` to form `Command L D Θ`. Fix an interpretation of the base types and pure symbols. A [proof of purity and acyclicity](sequents.md#execution-and-verification) for the consumer gives a result in the right-nested sum \(\mathrm{ExitVal}(D)\). The producer returns a value of type A. Write \(J(D,\Theta)\) for the command interface [`interaction`](../../Sonatina/Sequent.lean) and \(I(A,\Gamma)\) for the producer interface [`valueInteraction`](../../Sonatina/Sequent.lean). Both take environments as inputs.

The witness `w : Cover Γ Δ Θ` projects each environment \(\rho\) into the producer's inputs \(u\) and the inputs \(v\) retained by the consumer \(k\). The consumer and cover ([`Consumer.lens`](../../Sonatina/Sequent.lean)) determine a polynomial morphism ([`Container.Hom`](../../Prelude/Container/Core.lean))

$$
L:J(D,\Theta)\longrightarrow I(A,\Gamma),
\qquad
L.\mathrm{shape}(\rho)=u,\quad
L.\mathrm{position}(\rho,x)=\mathrm{run}(k,v,x).
$$

The caller sends \(u\) to the producer. On the way back the consumer turns its answer \(x\) into the selected exit and its payload. [`LargeSharing.secondExit`](../../Sonatina/Checks/Universes.lean) checks a postcondition that rejects the first exit even though both carry the same type. Running the morphism ([`Consumer.runCut`](../../Sonatina/Sequent.lean)) with the producer as provider gives the same function as interpreting the cut. The interpreter projects both environments in one traversal.

Suppose \(P\) specifies the producer and \(S\) specifies the command. The consumer premise ([`Consumer.Accepts`](../../Sonatina/Sequent.lean)) is `L.Lift S P` ([`Hom.Lift`](../../Prelude/Container/Action.lean)). For every input \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), it asks for an [`Action`](../../Prelude/Container/Action.lean) of type

$$
\sum_{a:P.\mathrm{Pre}(u)}
\prod_{x:\mathrm{Val}(A)}
\bigl(P.\mathrm{Post}(u,a,x)\to
S.\mathrm{Post}(\rho,h,\mathrm{run}(k,v,x))\bigr).
$$

This is the dependent polynomial action ([`DepPoly.act`](../../Prelude/Container/Section.lean)) of \(P\) at \(u\), with the caller's goal substituted at each possible answer. [`cutAction`](../../Sonatina/Checks/Universes.lean) checks this by definitional equality. The producer admission \(a\) must be chosen before the producer answers. The decoder can depend on the answer and on the evidence for that answer.

[`Producer.verifyCut`](../../Sonatina/Sequent.lean) is a dependent separating implication ([`PRSA.DWand`](../../Prelude/Separation.lean)). Fixing the producer \(p\) leaves an obligation for each compatible cover \(w\) and consumer \(k\). The formation rule ([`Sequent.cut`](../../Sonatina/Sequent.lean)) and the uncurried proof ([`cutPost`](../../Sonatina/Checks/Universes.lean)) use the same triple \(\langle p,w,k\rangle\). [`Action.eval`](../../Prelude/Container/Action.lean) applies the decoder to the actual response and its proof under the chosen admission. The cover accounts for syntactic occurrences. [`LargeSharing.sharedCut`](../../Sonatina/Checks/Universes.lean) checks this rule with an input used on both sides. Ownership of runtime memory needs a separate argument.

This rule combines [Rouvoet’s quantification over compatible extensions](sequents.md#sources) (§4.4, p. 79) with the one-call case of C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1 (2026), §§5.1–5.2, Definitions 5.1–5.2. A lift verifies the one-call implementation ([`Hom.toImplDep`](../../Prelude/Container/Verified.lean)) and its action can be recovered ([`ImplDep.action`](../../Prelude/Container/Verified.lean)). The interpreter needs no intermediate call tree.

The nested example ([`Nested.program`](../../Sonatina/Checks/Sequent.lean)) sends \((x,y)\) to a consumer that retains \(z\) and returns \((y,z,x)\). For arbitrary inputs, two admissions ([`Nested.fields`](../../Sonatina/Checks/Sequent.lean)) check the first and last fields after reduction ([`Nested.checked`](../../Sonatina/Checks/Sequent.lean)). The ordered contract ([`Nested.ordered`](../../Sonatina/Checks/Sequent.lean)) suffices. The producer also satisfies a weaker contract ([`Nested.tooWeak`](../../Sonatina/Checks/Sequent.lean)) allowing either order. When x is a left tag and y is a right tag, that contract permits the consumer to return a left tag in the first field. The first admission requires a right tag.

### What must a replacement producer prove?

Fix \(k,w,S\) and leave the producer open. [`Hom.demand`](../../Prelude/Container/Action.lean) computes a contract \(D\) at the producer’s own interface. At input \(u\), its admissions record every admitted caller that sends \(u\).

$$
\begin{aligned}
D.\mathrm{Pre}(u)
  &= \sum_{\rho:\mathrm{Env}(\Theta)}
     S.\mathrm{Pre}(\rho)\times(L.\mathrm{shape}(\rho)=u),\\
D.\mathrm{Post}(u,(\rho,h,e),x)
  &= S.\mathrm{Post}(\rho,h,L.\mathrm{position}(\rho,x)).
\end{aligned}
$$

The producer still runs on \(u\) alone. Its proof must work for every such \((\rho,h,e)\), including callers retaining different values. For a general polynomial where the response type depends on the input, the definition transports \(x\) along \(e^{-1}\) before decoding it.

| Question | Checked relationship |
| --- | --- |
| Does a particular producer \(p\) suffice? | Extract ([`Hom.toDemand`](../../Prelude/Container/Action.lean)) evidence of \(p\models D\) from a verified cut or verify the cut ([`Hom.ofDemand`](../../Prelude/Container/Action.lean)) from that evidence. The round trips preserve the caller proof ([`Hom.ofToDemand`](../../Prelude/Container/Action.lean)) and each provider witness ([`Hom.toOfDemand`](../../Prelude/Container/Action.lean)). |
| Can we use a supplied contract \(P\)? | A lift gives a specification map ([`Hom.demandMap`](../../Prelude/Container/Action.lean)) from \(D\) to \(P\). Conversely ([`Hom.ofDemandMap`](../../Prelude/Container/Action.lean)), the map supplies the lift. [`Evidence.map`](../../Prelude/Container/Section.lean) then takes evidence for \(P\) back to evidence for \(D\). |
| What happens under two calls? | For composable morphisms, deriving demand directly or in stages gives maps in both directions ([`Hom.demandTrans`](../../Prelude/Container/Action.lean)) and the same witness at the caller ([`nestedDemand`](../../PreludeTests/Container.lean)). |

Lean checks that the specification map, the one-call implementation and the separating rule yield the same cut evidence ([`cutEvidence`](../../Sonatina/Checks/Universes.lean)). Exactness here concerns satisfaction of \(S\). To justify a rewrite, \(S\) must require the observations that the replacement is obliged to preserve. A permissive specification can admit distinguishable results.

### Deriving obligations from a consumer

Fix the inputs \(v\) retained by a consumer \(k\). Let \(Q(x,r)\) describe what the caller requires of result \(r\) when the producer offers \(x\). For example, to eliminate a branch, require the observed result to agree with that of the proposed constant for every flag.

[`Consumer.Obligation`](../../Sonatina/Analysis/Consumer.lean) computes a type of evidence from \(k,v,Q\) by inspecting the consumer. Write \(d[v]\) for running a command in environment \(v\).

| Consumer | Evidence required |
| --- | --- |
| `covar i` | For each \(x\), prove \(Q(x,\mathrm{inject}(i,x))\) at the chosen occurrence ([`ExitVal.inject`](../../Sonatina/Sequent.lean)). |
| `muTilde d` | For each \(x\), prove \(Q(x,d[x::v])\). Multiple uses of x receive the same value ([`Consumer.sharedAgrees`](../../Sonatina/Checks/Consumer.lean)). |
| `drop d` | Prove \(Q(x,d[v])\) for every \(x\), even if the body discards it ([`Consumer.dropRequiresAll`](../../Sonatina/Checks/Consumer.lean)). At unit this is just \(Q((),d[v])\). |
| `caseSum l c r` | Write \((v_l,v_r)=c.\mathrm{split}(v)\). Prove \(Q(\mathrm{inl}(x),z)\) for l’s result at \(v_l,x\) and \(Q(\mathrm{inr}(y),z)\) for r’s result at \(v_r,y\) ([`Consumer.armSupports`](../../Sonatina/Checks/Consumer.lean)). |
| `split mask d` | For each \(x,y\), prove \(Q((x,y),d[\mathrm{mask.select}(x,y) +\!+ v])\). The body sees the selected fields. The postcondition sees the whole pair. |

[`Consumer.atInput`](../../Sonatina/Analysis/Consumer.lean) takes this evidence and an offered \(x\) to a proof of \(Q(x,\mathrm{run}(k,v,x))\). [`Consumer.ofInputs`](../../Sonatina/Analysis/Consumer.lean) takes a proof for every input back to the generated obligations. Starting from a pointwise proof and selecting an input after this translation recovers the same witness ([`Consumer.atInput_ofInputs`](../../Sonatina/Analysis/Consumer.lean)) at that input. The relation can carry data.

For a cut, [`Consumer.Requirements`](../../Sonatina/Analysis/Consumer.lean) projects the environment with the term's cover. For each \(\rho,h\) it asks for one producer admission \(a\) and generates the obligations at \(v\) with

$$
Q(x,r) = P.\mathrm{Post}(u,a,x) \to S.\mathrm{Post}(\rho,h,r).
$$

[`Consumer.toAccepts`](../../Sonatina/Analysis/Consumer.lean) turns this evidence into the semantic cut premise. [`Consumer.ofAccepts`](../../Sonatina/Analysis/Consumer.lean) goes back. Both preserve the choice of \(a\). Lean checks recovery of the postcondition witness ([`recoverPost`](../../Sonatina/Checks/Universes.lean)) at the actual producer result, with independent universes for the two contracts' admissions and postconditions.

The scope of \(a\) matters. Suppose one admission guarantees a zero payload on the left and the other guarantees it on the right. Neither admission covers both arms ([`Admissions.noShared`](../../Sonatina/Checks/Consumer.lean)), so `Requirements` fails for that contract. Yet every pure supplier satisfying it ([`Admissions.forEverySection`](../../Sonatina/Checks/Consumer.lean)) yields zero after the consumer discards the tag. Both postconditions hold at the same answer. Regrouping producer evidence ([`Admissions.regroup`](../../Sonatina/Checks/Consumer.lean)) lets the same cut ([`Admissions.verifyTogether`](../../Sonatina/Checks/Consumer.lean)) use both. This relies on a single pure answer. The [counterexample for permissions](../notes/prototype-audit.md#two-admissions-for-one-pure-result) shows why this conversion cannot authorize an effectful request. In general different caller admissions can require different choices ([`Admissions.perAdmission`](../../Sonatina/Checks/Consumer.lean)). The generated obligations characterize the given cut premise. Refuting that premise alone provides no distinguishing execution.

For small offered types in [`Structural`](../../Sonatina/Sequent.lean), [`Consumer.decideFinite`](../../Sonatina/Analysis/Consumer.lean) takes a decision procedure for each \(Q(x,r)\) and returns evidence or a refutation of the generated obligation. It holds \(v\) fixed and stops at the first failing input. The two-exit check ([`Consumer.secondExitRejected`](../../Sonatina/Checks/Consumer.lean)) rejects the wrong occurrence even when the payload agrees. Enumerating all combinations of offered fields and retaining their witnesses can cost exponential time and space.

In the checks, a nested case ([`Consumer.choose`](../../Sonatina/Checks/Consumer.lean)) swaps a pair on the last of three routes. The check rejects first projection ([`Consumer.projectionRejected`](../../Sonatina/Checks/Consumer.lean)) and accepts testing field equality ([`Consumer.symmetryAccepted`](../../Sonatina/Checks/Consumer.lean)). The symbolic rules require no enumeration. Both methods use the interpreter at command bodies. The exact demand can retain the whole consumer. Simplifying that contract and finding admissions automatically remain open.

### What does a case require of both arms?

The conditional exchange ([`Hole.branch`](../../Sonatina/Checks/Hole.lean)) takes a flag and two fields. Its two results ([`Hole.bothArms`](../../Sonatina/Checks/Hole.lean)) are \((x,y)\) on the left and \((y,x)\) on the right. Consider replacing the second arm so both return \((x,y)\). Both commands still consume the flag.

A caller that adds the field labels ([`Hole.sameSum`](../../Sonatina/Checks/Hole.lean)) accepts the replacement. First projection ([`Hole.differentFirst`](../../Sonatina/Checks/Hole.lean)) can distinguish it. For that observer the desired postcondition ([`Hole.keepFirst`](../../Sonatina/Checks/Hole.lean)) says that the first field equals \(x\).

Let \(P\) be the contract on the flag producer, with input environment \(u\). Write \(L_a\) and \(R_a\) for its postconditions on the left and right tags under admission \(a\). At each admitted joint input, the [case and unit rules](#deriving-obligations-from-a-consumer) on this consumer ([`Hole.selectOrder`](../../Sonatina/Checks/Hole.lean)) give

$$
\sum_{a:P.\mathrm{Pre}(u)}
  (L_a \to x = x) \times (R_a \to y = x).
$$

Reflexivity supplies the left proof. Symmetry puts the right equality in input order. This yields the exact requirement ([`Hole.requirement`](../../Sonatina/Checks/Hole.lean))

$$
\sum_{a:P.\mathrm{Pre}(u)}
\bigl(P.\mathrm{Post}(u,a,\mathrm{inr}(())) \to x = y\bigr).
$$

One admission \(a\) must cover both arms. This is sufficient ([`Hole.sufficient`](../../Sonatina/Checks/Hole.lean)) because the left arm already returns \(x\) first. It is necessary ([`Hole.required`](../../Sonatina/Checks/Hole.lean)) because the handler must also accept the right tag whenever allowed by that same admission. Separately, the producer must meet \(P\) for the cut rule to apply.

For a particular flag producer \(p\), the exact condition ([`Hole.flagCondition`](../../Sonatina/Checks/Hole.lean)) simplifies further. At every admitted input, if \(p\) returns the right tag, the retained fields must agree. Lean checks sufficiency ([`Hole.demandSufficient`](../../Sonatina/Checks/Hole.lean)) using the graph of the producer ([`Section.graph`](../../Prelude/Container/Section.lean)) and necessity ([`Hole.demandNecessary`](../../Sonatina/Checks/Hole.lean)) by evaluating the demand. When the producer forwards its input ([`Hole.sameFirst`](../../Sonatina/Checks/Hole.lean)), only right inputs require equality.

If the caller can retain any two tags, the same flag can arrive with unequal fields. Hence the producer must always choose left ([`Hole.onlyLeft`](../../Sonatina/Checks/Hole.lean)). A command that consumes the flag and returns left ([`Hole.alwaysLeft`](../../Sonatina/Checks/Hole.lean)) meets the unrestricted demand. This preserves first projection. Eliminating the flag input itself is a different transformation.

## Refilling a command

Fix a pure, acyclic command \(d:\mathrm{Command}\,L\,D\,\Gamma\) and a [dependent specification](sequents.md#execution-and-verification) \(S\) on its environments and results. [`Command.refill`](../../Sonatina/Sequent.lean) requires four pieces of data.

1. A factorization ([`Hole.Factor`](../../Sonatina/Core/Hole.lean)) with a context \(K:X\to\mathrm{Command}\,L\,D\,\Gamma\), an original filler \(x_0:X\) and evidence \(K(x_0)=d\). Reconstruction transfers both restrictions to the original filling.
2. A proposed filler \(x:X\) and evidence that \(K(x)\) is pure and acyclic. Other possible fillings may have effects or loops.
3. For every environment \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), evidence that running \(K(x_0)\) and \(K(x)\) in \(\rho\) selects the same exit with the same payload.
4. Evidence of \(d \models S\).

The rule [pulls the tests back through the context](../../ARCHITECTURE.md#pulling-observations-back-through-a-context). It uses reconstruction and result equality to transport the original postcondition at the same \(\rho\) and \(h\). The result is evidence of \(K(x) \models S\).

In the tensor example ([`Hole.factor`](../../Sonatina/Checks/Hole.lean)) the pass supplies the hole at the body of `split`. For the replacement that exchanges the fields, take \(Q(p,r)\) to mean \(f(p)=f(r)\). The generated obligation reduces to \(f(x,y)=f(y,x)\) for all \(x,y\). This is sufficient ([`Hole.exchange`](../../Sonatina/Checks/Hole.lean)) and necessary ([`Hole.necessary`](../../Sonatina/Checks/Hole.lean)) for this factorization with all inputs admitted. A sum of labels ([`Hole.swapped`](../../Sonatina/Checks/Hole.lean)) passes even for unequal fields. That agreement licenses a candidate for this observer. Transporting arbitrary postconditions requires equality of the whole pair, as in [`equalInputs`](../../Sonatina/Checks/Hole.lean).

## Eliminating a nested exchange

[`Exchange.find`](../../Sonatina/Analysis/Exchange.lean) searches a command returning \(A \otimes A\). It follows cuts and joins whose consumer is a case with a right arm of the form `drop body` at unit. At the final cut it recognizes a consumer that splits the incoming pair and returns the two bound occurrences in reverse order. The covers distinguish the occurrences even when every input has the same type.

The hole is the whole exchanging consumer. [`Site.factor`](../../Sonatina/Analysis/Exchange.lean) reconstructs the input with [`Exchange.swap`](../../Sonatina/Analysis/Exchange.lean) in that hole. Plugging `covar` instead sends the pair straight to the result. This preserves the producer's own ordering ([`Rewrite.keepProducerOrder`](../../Sonatina/Checks/Exchange.lean)). It needs no substitution for bound variables and builds no identity substitution for unrelated inputs.

The same traversal derives a relation \(H(\rho,z)\) describing which pair reaches the hole. At each cut or join let \((u,v)\) be the projections of \(\rho\) along the cover. At a case with cover c write \(v_r\) for the right projection of \(v\) along c.

| Site | Condition for reaching the hole with \(z\) |
| --- | --- |
| Pair supplier \(p\) at the exchange | \(p(u)=z\) |
| Tag producer \(p\) with a right subtree \(r\) | \(p(u)=\mathrm{inr}(()) \land H_r(v_r,z)\) |
| Tag command at a join | It must resume at the bound exit with the right tag, then reach the hole in the right subtree at \(v_r\) ([`Rewrite.joinedCondition`](../../Sonatina/Checks/Exchange.lean)). An outer exit bypasses the handler. |

Discovery operates on syntax. The exchange proof uses a signature with empty effects ([`NoEff`](../../Sonatina/Sequent.lean)). For every filler, [`Site.visit`](../../Sonatina/Analysis/Exchange.lean) identifies the whole result with the filler's answer on a reached pair. [`Site.cover`](../../Sonatina/Analysis/Exchange.lean) accounts for every input, including those where every filler gives the source result. Thus the exact obligation ([`Site.Need`](../../Sonatina/Analysis/Exchange.lean)) for admission \(D\) and observer \(f\) is

$$
\forall \rho,\ D(\rho) \to \forall (x,y),\ H(\rho,(x,y)) \to f(y,x)=f(x,y).
$$

[`Site.sufficient`](../../Sonatina/Analysis/Exchange.lean) supplies the pulled-back tests for [`Site.certify`](../../Sonatina/Analysis/Exchange.lean). Conversely, agreement of the whole commands implies this condition ([`Site.necessary`](../../Sonatina/Analysis/Exchange.lean)). With first projection the condition reduces to equality of the fields only when the producer delivers right ([`Rewrite.firstCondition`](../../Sonatina/Checks/Exchange.lean)). A second right arm contributes a second guard ([`Rewrite.nestedCondition`](../../Sonatina/Checks/Exchange.lean)). No field values are enumerated.

The caller keeps the search result and supplies a proof, a refutation or no decision. Symmetry ([`Exchange.bySymmetry`](../../Sonatina/Analysis/Exchange.lean)) suffices for every path. [`Exchange.select`](../../Sonatina/Analysis/Exchange.lean) passes the original and any certified alternative to [`Candidate.choose`](../../Sonatina/Core/Choice.lean). A miss, refutation or unknown condition leaves the original alone. Ties favor the original. The pass has no general solver for arbitrary observers or admissions.

The selected sum-preserving term can change the pair ([`Rewrite.differentAnswers`](../../Sonatina/Checks/Exchange.lean)). For this particular exchange, first-projection agreement implies full equality ([`Site.samePair`](../../Sonatina/Analysis/Exchange.lean)). [`Site.refill`](../../Sonatina/Analysis/Exchange.lean) uses full equality at every inhabited precondition to transport the original proof at the same admission. With the guarded input contract and the test cost, the winner is definitionally this refill. [`Rewrite.selectedEvidence`](../../Sonatina/Checks/Exchange.lean) uses the winner's certificate to carry a dependent receipt to its result.

### Cost of the exchange pass

Run `lake build Sonatina.Analysis.Exchange` followed by `python3 scripts/benchmark_exchange.py`. The [native probe](../../scripts/benchmark_exchange.lean) times search, direct reconstruction and certified reconstruction in separate batches. The last two phases start from the same sites. Each batch crosses 8,192 right arms. Selection and execution checks run outside the timings.

| Nesting depth | Searches per batch | Small allocations per search | Per direct reconstruction | Per certified reconstruction |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 1,024 | 14 | 27 | 28 |
| 64 | 128 | 70 | 195 | 196 |
| 512 | 16 | 518 | 1,539 | 1,540 |

On Lean 4.29, macOS arm64, the five-run median times across these fixtures ranged from 341 to 494 µs per search batch, 250 to 408 µs for reconstruction and 261 to 389 µs for certified reconstruction. Counts include the harness and measure small allocations with `IO.getNumHeartbeats`. Increasing the shared left arm from 1 to 1,024 wrappers left counts unchanged. Pointer checks found the original sibling at every rebuilt level and distinguished fresh controls.

The runtime retains a plug closure and the syntax data needed to rebuild the path. The reachability predicate, equations and symmetry proof erase. The timings include constructing a certified term given that proof. They exclude Lean elaboration, proof search and the caller's cost function. Both descent and reconstruction use stack space with nesting depth. The largest measured depth is 512.

## What does Stele elaboration establish?

The [scoped builders](../../ARCHITECTURE.md#how-do-named-locals-become-sequents) enforce binding and typing. For example, [`Builder.shared`](../../Sonatina/Checks/Frontend.lean) reads the same occurrence twice even in the presence of another variable of the same type, and [`Builder.unused`](../../Sonatina/Checks/Frontend.lean) drops an unused first field. [`CrossTarget.sameAnswer`](../../Backend/Checks/CrossTarget.lean) compares the EVM and register results for the same scoped source and input word.

[`Stele.ContractDecl`](../../Frontend/Stele/Syntax.lean) describes a runtime with explicit selectors, scalar slots and nested mappings. [`Stele.elaborate`](../../Frontend/Stele/Elaborate.lean) produces a closed, single-word command or a [`SteleError`](../../Frontend/Stele/Syntax.lean). [`Stele.elaborateABI`](../../Frontend/Stele/Elaborate.lean) pairs the word with a byte count so a void return and a returned zero remain distinguishable. [`Stele.compilerFor`](../../SonatinaExamples/Stele/Compiler.lean) accepts the corresponding [`mixedReturn`](../../SonatinaExamples/Stele/Link.lean) encoder. At run time the dispatcher requires at least four bytes, extracts the high four bytes of the first word and requires at least `4 + 32 × arity` bytes for the selected method. Trailing bytes are accepted. For nonempty parameter lists the modern decoder also requires fewer than 2²⁵⁵ bytes after the selector, since its length comparison is signed. Boolean arguments must be below 2 and addresses below 2¹⁶⁰. Missing selectors and malformed arguments take the abort path.

The [Stele provider](../../Frontend/Stele/Dialect.lean) reads the call environment and models full-word storage, pair hashing and event permission. [`Stele.grant`](../../Frontend/Stele/Dialect.lean) checks separate read and write permissions on normalized keys. The executable [`Stele.machine`](../../Frontend/Stele/Dialect.lean) alone cannot establish those permissions. Every executed request needs admission, including accesses before a revert. [`Grants.verify`](../../SteleBridge/Grants.lean) derives partial correctness from the dispatcher’s access check. A [total derivation](#verifying-loops-and-aborts) also supplies a terminating source run.

[`Truth.runABI`](../../SonatinaExamples/Stele/Truth.lean), [`Pow.runABI`](../../SonatinaExamples/Stele/Pow.lean) and [`Reuse.runABI`](../../SonatinaExamples/Stele/Execution.lean) cover arbitrary initial worlds and calldata with length below 2²⁵⁶. Payment is interpreted as a word. [`Pow.verify`](../../SonatinaExamples/Stele/Pow.lean) tracks `r = 2^i` and `i ≤ n`, with decreasing rank `n − i`. [`Backend.Program.ofTotal`](../../Sonatina/Backend/Program.lean) transports each total derivation to the assembled code. The [runtime measurements](../../ROADMAP.md#scalar-stele-runtime-m6-7a) are examples of these quantified results.

[`Stele.elaborateShared`](../../Frontend/Stele/Elaborate.lean) factors public methods forwarding their single argument to a common [verified procedure](../../SonatinaExamples/Stele/Reuse.lean). The dispatcher keeps the selector across one call and resumes a method-specific continuation. [`Reply.fallible`](../../Backend/Evm/Lower/Interface.lean) requires the same placed fragment to implement both a normal reply and a clean revert. [`Reuse.readOnly`](../../SonatinaExamples/Stele/Execution.lean) excludes every access on `f`. [`Reuse.store`](../../SonatinaExamples/Stele/Execution.lean) preserves the raw contents of every slot except zero on a successful `g`. [`Stele.overflow`](../../SonatinaExamples/Checks/Stele.lean) covers both methods when the mathematical result exceeds a word.

The scalar frontend accepts explicit range checks on arithmetic with scalar operands, nested explicit checks and nonnegative affine expressions such as `2*v+1`. It [rejects ambiguous intermediates](../../Frontend/Checks/Stele.lean) when wrapping could change a later range test. General call graphs and calls outside the unary forwarding pattern remain open.

## Which Stele runtimes refine the pinned specifications?

The [ingestion function](../../SteleBridge/Ingest.lean) traverses scalar and mapping declarations, expressions, local assignments, storage, events, branches, loops, guards and internal calls. It uses the [Keccak selectors](../../SteleBridge/Selectors.lean) and the source configuration’s storage layout. It rejects packed storage, immutables, transient access, external calls, allocation, aggregates, signed and bitwise operations and multiple results. [`ingestTruth`](../../SteleBridge/Ingest.lean), [`ingestPow`](../../SteleBridge/Ingest.lean) and [`ingestReuse`](../../SteleBridge/Ingest.lean) prove equality to the actual inputs of the three compilers. Ingestion alone does not certify execution.

### Automatic scalar certificates

[`SteleBridge.compile`](../../SteleBridge/Admission.lean) takes a layout and an EquiVM declaration. To apply [`compile_refines`](../../SteleBridge/Compiler.lean), show that the call returned the code and [`Layout.Agrees`](../../SteleBridge/Admission.lean) holds. The latter equates each supplied selector’s four bytes with the first four Keccak bytes of its canonical signature. It also requires the default external ABI and Solidity storage backend for this layout. [Mapping coverage](../../SteleBridge/Cells.lean) checks the location of every complete key chain. Runtime ingestion ignores the constructor. The configuration may specify its own deployment. The executing account must exist. [`compile_refines_stateless`](../../SteleBridge/Compiler.lean) needs no owner when the declaration has no storage.

- **Admission.** [`admit`](../../SteleBridge/Admission.lean) requires a nonempty transition list, distinct four-byte selectors, argument areas smaller than 2²⁵⁵ bytes, and full-width uint256 storage leaves at offset zero. Elaboration checks scope, types and slot uniqueness. Boolean and address inputs and results are scalar ABI values. Packed storage, internal functions and calls, dynamic values and multiple results are outside this certificate.
- **Arithmetic.** [`Admission.checked`](../../SteleBridge/Admission.lean) rejects unchecked arithmetic. At a statement expression root, [`Admission.guarded`](../../SteleBridge/Admission.lean) also admits subtraction of checked operands after a dominating `require(x ≥ y)` or `require(y ≤ x)`. [Facts](../../SteleBridge/Guard.lean) about pure locals survive unrelated assignments. Any mutation clears storage-dependent facts. Branches and loops start and finish with empty fact sets. [`Elab.guardedSub`](../../SteleBridge/ElabBinary.lean) uses the comparison to justify modular subtraction. [Mutation checks](../../SteleBridge/Checks/Guard.lean) reject stale bounds. A uint256 range guard checks scalar operands or an explicitly nested guard. For a nonnegative affine expression it checks the final integer against a [single bound](../../SteleBridge/ElabAffine.lean). [`Elab.exprSim`](../../SteleBridge/ElabExpr.lean) also covers division and remainder by zero, comparisons, Boolean short-circuiting, caller, payment, locals and storage reads.
- **Mappings.** Keys may be uint256, address or bool. The [index resolver](../../SteleBridge/Keys.lean) starts at the declaration index, hashing each key word followed by the current slot as two big-endian words. For `allowance[owner][spender]` it computes `keccak256(spender ++ keccak256(owner ++ 1))`. [`hashScratch`](../../SonatinaExamples/Stele/Compiler.lean) preserves memory from byte 64 onwards. [`Elab.map_ok`](../../SteleBridge/Events.lean) proves evaluation of the right-hand side first, then indices from left to right, then the write.
- **Events.** [`Elab.emit_ok`](../../SteleBridge/Events.lean) checks arguments from left to right and emits one empty `LOG0` on success. A failed argument reverts before the permission check. This preserves the EquiVM observation, which excludes log contents. Clients that consume Solidity event topics or data need a stronger contract.
- **Finite execution.** [`elaborateABI_sound`](../../SteleBridge/Compiler.lean) combines [selector dispatch](../../SteleBridge/Dispatch.lean), [`Decode.calldata`](../../SteleBridge/Decode.lean) and [`Elab.statements_ok`](../../SteleBridge/Statements.lean). A branch or [loop](../../SteleBridge/While.lean) resumes its continuation with the updated local frame. The proof inducts on observations and accepts explicit or fallthrough void returns. [`ExactStorage`](../../EvmBridge/Slots.lean) distinguishes a missing cell from an explicitly stored zero. [`Static.checked`](../../SteleBridge/Static.lean) verifies that the [forbidden-access monitor](../../Backend/Evm/Lower/Progress.lean) assembles to the same code, so [`reachesIn_to_Ξ_static`](../../EvmBridge/Prefix.lean) can stop a static frame at its first forbidden store or log after any number of reads. [Log-only executions](../../EvmBridge/Exact.lean) also work without an owner account.
- **Divergence.** A single timeout at fuel `k` need not spend `k` gas. [`Progress.firstVisits`](../../Backend/Evm/Checks/Dialects.lean) checks two immediately exiting loops that assemble to STOP. [`StateProgram.progress`](../../Backend/Evm/Lower/Program.lean) allows the initial nesting depth. If every approximation times out, [`StateProgram.diverges`](../../Backend/Evm/Lower/Program.lean) yields a confined prefix costing at least any requested amount. For [access-free prefixes](../../EvmBridge/Prefix.lean) it suffices to exceed the available gas. Storage gas in the local machine is an upper bound, so [`reachesIn_to_Ξ_oog`](../../EvmBridge/Prefix.lean) uses a conservative threshold of 22,100 times the available gas. This suffices for divergence without a termination argument.

### Functional and sufficient-gas certificates

Each theorem uses the [pinned EquiVM and Cancun EVMLean](../../CITATIONS.md#pinned-lean-dependencies) relations. The environment must contain the emitted code and its calldata size must be below 2²⁵⁶. Gas, initial substate, original account map and permission mode are arbitrary. The [ABI lemmas](../../SteleBridge/ABI.lean) link the selector table and argument decoder to reads at byte offsets 0 and 4. Missing methods and decoding failures both require an EVM revert. [Source derivations](../../SteleBridge/Bodies.lean) distinguish those failures from nonpayable, range and overflow reverts. On success the observed return bytes encode the source value and the final account maps agree exactly. The relation does not require equality of gas, substate or revert payloads.

| Runtime theorem | Additional precondition | Sufficient frame gas |
|---|---|---|
| [`SteleBridge.Truth.refines`](../../SteleBridge/Truth.lean) | None | [103](../../SteleBridge/Truth.lean) |
| [`SteleBridge.Pow.refines`](../../SteleBridge/Pow.lean) | None | [`Pow.sufficientGas`](../../SteleBridge/Pow.lean) uses 254 + 85 × min(n, 255), at most 21,929. Here n is the zero-padded word at offset 4. |
| [`SteleBridge.Reuse.refines`](../../SteleBridge/Reuse.lean) | [`ownerPresent`](../../SteleBridge/Reuse.lean) in the initial map | [`Reuse.sufficientGas`](../../SteleBridge/Reuse.lean) uses 22,397 for either method. |

The unconditional relations permit out-of-gas. Each sufficient-gas theorem, including [`Truth.sufficientGas`](../../SteleBridge/Truth.lean), supplies [`Tx.Matched`](../../SteleBridge/Runtime.lean) and excludes that exception. [`powGasCap`](../../SteleBridge/PowGas.lean) counts iterations of the compiled loop. [`reuseBounds`](../../SteleBridge/ReuseGas.lean) bounds the shared call and return, including reverts. Both proofs check the reflected instruction lists against the actual compiler output in the kernel.

[`endsIn_to_Ξ_readOnly`](../../EvmBridge/Exact.lean) keeps the entire account map unchanged on traces without storage or log accesses, even for a missing owner. For Reuse the local machine starts with a non-word sentinel at slot zero. A successful `g` must replace it with a word, and its local cost precludes two stores. [`endsIn_to_Ξ_writeOnly`](../../EvmBridge/Exact.lean) therefore identifies the unique update in any present owner account, independently of its initial contents. With permission disabled that same store produces a static violation. Payment and arithmetic failures happen before the write and revert even in a static frame.

**Executable comparison.** [The differential driver](../../scripts/stele_diff.lean) runs `Stele.Interp` and Cancun Ξ on [78 messages](../../SteleBridge/Checks.lean), including 24 ERC20 calls and six storage-key and event probes, and compares both with the specified observations. This regression suite supplies no proof evidence. The scope is runtime execution only. Constructors, deployment and dynamic allocation remain separate obligations.

## What must a backend prove?

For a command with one public result, [`Backend.Program`](../../Sonatina/Backend/Program.lean) fixes the emitted code, input decoder, output encoder and optional cost ceiling. Its source interpreter is [`ElgotModel.rel`](../../Sonatina/Sequent/Rel.lean) for the provider in [`Backend.Runtime`](../../Sonatina/Backend/Machine.lean). The runtime relates resources to the initial world, specifies allowed accesses and interprets clean stops. The type of a value may vary with its base sort.

- Given an authorized finite return, `sound` supplies a cost within the ceiling, confined execution, the encoded result and a refined final world satisfying the runtime change relation. [`Backend.Program.soundFree`](../../Sonatina/Backend/Program.lean) obtains the finite path for acyclic code from the provider's free execution.
- [`Backend.Program.framed`](../../Sonatina/Backend/Program.lean) restricts the entry refinement to the sent resources, then uses [`Command.localEval`](../../Sonatina/Sequent/Rel.lean) to rejoin the same caller frame. The target's preservation law applies to its observable world. On EVM this covers storage and logs. Scratch and spill memory have a [separate footprint proof](#where-do-live-values-go-beyond-dup16).
- [`Backend.Program.framedAbort`](../../Sonatina/Backend/Program.lean) transfers a clean stop to the whole runtime. [`Backend.Clean`](../../Sonatina/Backend/Program.lean) requires the postcondition to rule out stops with no target interpretation. A fault need not implement a clean abort.
- [`Backend.Program.ofTotal`](../../Sonatina/Backend/Program.lean) and [`Backend.Program.framedTotal`](../../Sonatina/Backend/Program.lean) compute a source path and receipt. The [result](../../Sonatina/Backend/Program.lean) indexes the receipt and the proof of target execution by that same outcome. With a partial derivation the caller must supply a finite path.

### What reaches a selected artifact?

[`Backend.Compiler`](../../Sonatina/Backend/Compiler.lean) certifies the artifact's actual code and the bound projected from its cached metrics. [`Compiler.runSelected`](../../Sonatina/Backend/Compiler.lean) obtains the receipt from the total derivation of the source. Relational equivalence gives a path at the winning term with exactly the same value and resource post-state or stop. That agreement cannot exclude a transient access to an unauthorized slot. The caller supplies a separate verification derivation for the winner, which can be partial and have a different postcondition. [`Compiler.runSelectedFramed`](../../Sonatina/Backend/Compiler.lean) applies the frame rule to that execution. The concrete access policy must exclude the retained resources.

[`TargetBridge`](../../Sonatina/Backend/Machine.lean) specifies an external observation under explicit entry conditions. [`Program.toOracle`](../../Sonatina/Backend/Program.lean) and [`Compiler.runSelectedOracle`](../../Sonatina/Backend/Compiler.lean) use the same cost and outcome as the confined execution. [`cancunBridge`](../../EvmBridge/Target.lean) requires a fresh world, matching code, calldata, account storage and permissions. [`Calls.linkedCalls`](../../EvmBridge/Checks/Calls.lean) applies this bridge to the verified two-call program. The [gas condition](#which-encoded-programs-refine-a-cancun-frame) still applies.

### How does the register machine test the contract?

[`Reg.Live`](../../Backend/Reg/Layout.lean) maps each required occurrence to a register carrying its tagged value. A cover can name the same register on both sides. The layout follows each branch's support and the binder's mask, and a loop overwrites its state register while retaining captured registers. [`Sequent.noHead`](../../Sonatina/Sequent/Unused.lean) proves that no finite return targets a given join handler, so both backends can omit the handler.

[`Reg.Run`](../../Backend/Reg/Machine.lean) counts execution steps through structured blocks. The nesting of invocations is the call stack. Each [`Reg.Link`](../../Backend/Reg/Machine.lean) saves the caller's file, destination and continuation while the shared body runs in a fresh file. A returning call restores the file except for its result register. Aborting drops the pending links. [`Reg.exec`](../../Backend/Reg/Exec.lean) uses fuel to bound derivation depth and returns a checked execution on success. Expression trees are evaluated within instructions, so these steps are specific to the control machine.

## Lowering pure sequents to typed bytecode

The optimizer and the EVM compiler consume the same [sequent syntax](sequents.md#judgments-and-rules). [Stateful lowering](#from-storage-requests-to-evm-execution) and pure lowering share one traversal. [`Lower.compileWith`](../../Backend/Evm/Lower/Pure.lean) takes a pure, acyclic command, uses [`Command.Verify.trivial`](../../Sonatina/Sequent/Verify.lean) for its request contract and indexes the result by the command's pure meaning.

### What does a placed fragment promise?

[`Placed`](../../Backend/Evm/Typed.lean) locates a fragment in a larger opcode list, over a half-open interval of instruction indices. Imports and exports are absolute **byte offsets**. [`assemble_placed`](../../Backend/Evm/Typed.lean) supplies placement of the entire closed program. [`Placed.seq`](../../Backend/Evm/Typed.lean) and [`Placed.block`](../../Backend/Evm/Typed.lean) split it into child placements with the exact address vectors computed by the composition witness. [`Entry.route`](../../Backend/Evm/Typed.lean) transports a machine invariant at each label height through those vectors. [`intendedEntry`](../../Backend/Evm/Checks/Typed.lean) transfers an invariant that distinguishes two entry indices at height one.

A jump needs the **particular** handler chosen at the source. [`Placed.link`](../../Backend/Evm/Typed.lean) gives the address used by that import, its resolved opcode index, the destination instruction there and the placement of the handler immediately afterwards. The proof of [`Placed.runJump`](../../Backend/Evm/Steps.lean) reaches that index with the specified stack. [`Lower.bypass`](../../SonatinaExamples/Checks/Lower.lean) distinguishes two nested handlers at height one. The inner exit adds nine before the outer multiplication by seven. Bypassing the inner exit at input two returns 14 instead of 77.

### How do internal calls return?

A [`CallTable`](../../Sonatina/Dialects/Calls.lean) gives each index an input and output type, a body with one parameter and one return, and a dependent postcondition. Its total verification covers every argument and initial state, including faults. [`CallTable.machine`](../../Sonatina/Dialects/Calls.lean) executes this evidence. [`CallTable.path`](../../Sonatina/Dialects/Calls.lean) ties the reply to the body's relational evaluation. [`CallTable.localMachine`](../../Sonatina/Dialects/Calls.lean) uses locality of the underlying provider and a classification of bad stops. [`Calls.nested`](../../Sonatina/Checks/Dialects.lean) invokes an earlier table twice from a later one in a composite signature.

[`Calls.compile`](../../Backend/Evm/Lower/Calls.lean) uses the ordinary lowering traversal with [`Exits.subroutine`](../../Backend/Evm/Lower/Simulation.lean). The callee sees the argument, then a return byte offset, then the caller's untouched stack suffix. [`Calls.perform`](../../Backend/Evm/Lower/Calls.lean) reserves the PC as a right-hand occurrence in the operand cover. [`Fragment.pushLabel`](../../Backend/Evm/Typed.lean) pushes that local return label before computing the argument. [`Fragment.callJump`](../../Backend/Evm/Typed.lean) accounts for the callee peak plus the retained suffix. [`Calls.Fits`](../../Backend/Evm/Lower/Calls.lean) requires equal emission at **every** placement and a relative peak bound to reuse a body at a different caller depth.

[`Calls.attach`](../../Backend/Evm/Lower/Calls.lean) binds one imported entry. An overlapping cover can contract multiple references to that entry. The [`Calls.Offers`](../../Backend/Evm/Lower/Calls.lean) premise identifies the required body at the resolved address. [`Calls.link`](../../Backend/Evm/Lower/Calls.lean) consumes a closed set of obligations and returns a [`StateProgram`](../../Backend/Evm/Lower/Program.lean). The linker uses the stack path with zero local spill slots. The ordinary runtime change relation and bytecode write ceiling remain applicable. For the two-call mixer, [`Checks.spillFrame`](../../Backend/Evm/Checks/Calls.lean) uses the driver's write ceiling to prove that every reachable state preserves all bytes at offsets 64 and above. A caller with existing live spill slots needs a runtime that protects those bytes.

[`assemble_jump`](../../Backend/Evm/Typed.lean) requires [`Fragment.Direct`](../../Backend/Evm/Typed.lean) for the literal immediately preceding an unconditional jump. A dynamic return needs a different argument. [`ReturnCode.subroutine`](../../Backend/Evm/Lower/Transfer.lean) moves the pinned PC above the result using the available SWAP instructions, so results wider than sixteen words are rejected. [`Calls.runSite`](../../Backend/Evm/Lower/Calls.lean) supplies the exact target proof to [`Placed.runJumpDyn`](../../Backend/Evm/Steps.lean), follows the return marker and preserves the caller suffix. A clean abort skips resumption. [`Calls.compiledInc`](../../EvmBridge/Checks/Calls.lean) checks the compiled bytes in a Cancun frame with at least 91 gas under the bridge's environment and storage hypotheses.

### How does the induction follow the syntax?

- [`Lower.Input`](../../Backend/Evm/Lower/Interface.lean) loads a context in occurrence order. [`Lower.wordFlag`](../../Backend/Evm/Lower/Pure.lean) reads the words at byte offsets 0 and 32 and normalizes the second to a Boolean. The observer is the entire returned word and unchanged storage. Gas is a selection criterion.
- [`Lower.width`](../../Backend/Evm/Lower/Layout.lean) assigns no words to zero and unit, one to a base type, the sum of the widths to a tensor and the larger width plus one to a sum. [`Lower.enc`](../../Backend/Evm/Lower/Layout.lean) concatenates tensor components and prefixes sum payloads with a tag and enough zeros to reach that width. [`Lower.encLength`](../../Backend/Evm/Lower/Layout.lean) and [`Lower.encInj`](../../Backend/Evm/Lower/Layout.lean) establish the size and injectivity at each type. [`Lower.unpack`](../../Backend/Evm/Lower/Rules.lean) applies the field mask using [`Lower.trimCtx`](../../Backend/Evm/Lower/Operands.lean). Keeping both fields costs no instructions. Keeping just the first releases the second beneath it, while keeping just the second pops the first. Dropping both releases their combined width. [`Payloads.pairMasks`](../../SonatinaExamples/Checks/Lower.lean) checks assembly, gas and the returned word for all four masks with two words per field.
- [`Lower.divide`](../../Backend/Evm/Lower/Operands.lean) routes a cover in whole values. [`Lower.move`](../../Backend/Evm/Lower/Shuffle.lean) copies a shared block of \(k\) words under \(d\) other words with \(k\) repetitions of DUP\((d+k)\). Each push brings the preceding source word to the same depth. A last use rotates the block into position, with no instructions when it is already at the top. [`Modular.sharedDepth`](../../Backend/Evm/Checks/Typed.lean) checks one DUP2 for three gas. [`Payloads.pairBinder`](../../SonatinaExamples/Checks/Lower.lean) exercises sharing a bound pair.
- A [`Lower.PureCode`](../../Backend/Evm/Lower/Interface.lean) certificate implements a primitive on its encoded argument at the given height. Its [`Runs`](../../Backend/Evm/Steps.lean) proof preserves the stack suffix and the entire [`World`](../../Backend/Evm/EvmMachine.lean) at every placement, for arbitrary memory, active word count, storage and prior logs. It establishes an exact charge with no permission for storage or log operations, excluding even a discarded load.
- A case emits a conditional jump, the fall-through arm and a labeled arm. JUMPI consumes the tag. [`Lower.arm`](../../Backend/Evm/Lower/Rules.lean) discards the chosen arm's padding and uses [`Lower.trimCtx`](../../Backend/Evm/Lower/Operands.lean) to keep its support. [`Payloads.asymmetricSum`](../../SonatinaExamples/Checks/Lower.lean) tests both unequal payloads. [`Lower.unite`](../../Backend/Evm/Lower/Exits.lean) contracts imports only at matching occurrences and heights.
- A join pins the handler's captures under the body. A direct exit delivers its payload above those captures. The last arm may fall through to the handler ([`Placed.seqLink`](../../Backend/Evm/Typed.lean)). An outer exit removes exactly the skipped frames beneath the payload. [`Lower.clear`](../../Backend/Evm/Lower/Shuffle.lean) rotates through just the payload and pops one word at a time. With zero-width payloads each removal is a POP. At width one it takes SWAP1 and POP. [`Payloads.capturedJoin`](../../SonatinaExamples/Checks/Lower.lean) exercises a captured handler.
- For acyclic code the gas bound adds sequential charges, takes the maximum of the two branch costs including the destination charge on the taken path, and budgets the handler even on paths that may bypass it. The stack check includes the transient PUSH before a jump.

The interpreter runs lowering, layout and emission through a tail loop ([`Bounce.run`](../../Sonatina/Bounce.lean)). [`Fragment.byteSize`](../../Backend/Evm/Typed.lean) and [`Fragment.maxStack`](../../Backend/Evm/Typed.lean) fold over the instructions without constructing a layout. Their agreement with the assembler at arbitrary base offsets is checked by [`estimates`](../../Backend/Evm/Typed.lean). The [stress probe](../../ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) exercises deep terms with small interfaces.

### Where do live values go beyond DUP16?

[`Lower.compilePlaced`](../../Backend/Evm/Lower/Spill.lean) tries the ordinary stack lowering first. If the program fits the selected peak, the fragment stays unchanged. Otherwise [`Lower.window`](../../Backend/Evm/Lower/Window.lean) keeps a suffix of whole bindings on the stack and saves the prefix. A straight-line tail can use both kinds of binding. If temporaries exceed the budget, the compiler retries once with a smaller suffix. Control flow and unsupported windows use a conservative memory placement. [`Lower.compileSpilling`](../../Backend/Evm/Lower/Spill.lean) exposes the usual word-returning certificate and [`StateProgram.spillSlots`](../../Backend/Evm/Lower/Program.lean).

The policy limits the resident stack window. The physical peak also includes the eager loader, address pushes, primitive temporaries and whole exit payloads. Assembly still checks the 1,024-word ceiling and the width of every jump immediate. The [two policies](../../ROADMAP.md#milestone-vi-front-1--evm-placement-m6-2) show how a smaller window can lower actual gas while raising the conservative bound. Each memory instruction can charge its full expansion cap in the bound.

- [`Lower.Placement`](../../Backend/Evm/Lower/Placement.lean) assigns each occurrence either a count of words below its contiguous stack block or the first slot of its memory block. [`Located`](../../Backend/Evm/Lower/Locations.lean) interprets both cases. In an all-memory environment [`SlotsHold`](../../Backend/Evm/Lower/Placement.lean) bounds every live slot by the next free slot. Cover projections can share the same immutable location. Fresh stores advance this frontier. Alternative arms, completed scopes and successive iterations can reuse dead slots.
- [`Lower.save`](../../Backend/Evm/Lower/Slots.lean) writes top-first starting at byte `64 + 32 * slot`. [`Lower.loadSlots`](../../Backend/Evm/Lower/Slots.lean) reads in reverse order with one literal push and MLOAD per word, independently of depth. [`StackRanged.reachesIn`](../../Backend/Evm/EvmMachine.lean) and [`memReadWord_writeWord_of_lt`](../../Backend/Evm/EvmMachine.lean) justify exact round trips for arbitrary initial memory. A [masked split](../../Backend/Evm/Lower/Bind.lean) of a resident variable projects offsets. [`Spill.aliasDrop`](../../Backend/Evm/Lower/Bind.lean) discards its location without emitting cleanup.
- [`Lower.SpillSafe`](../../Backend/Evm/Lower/Interface.lean) requires refinement and a same-resource transition to survive changes to high memory and the active-word count whenever storage, logs and the two low words agree. Returning primitives compiled for [`Runtime.protect`](../../Backend/Evm/Lower/Interface.lean) at byte 64 preserve every byte at and above 64. [`WordStorage.spillSafe`](../../Backend/Evm/Storage.lean) and [`compileKVProtected`](../../Backend/Evm/Dialects/KVStorage.lean) discharge the two sides for storage. A runtime requiring all high bytes to remain unchanged can use the stack path or reserve a separate compiler region in its contract.
- The compiler reserves `[64, 64 + 32 * spillSlots)`. [`Keeps`](../../Backend/Evm/Lower/Resident.lean) protects both older live slots and bytes above the allocation at continuation boundaries. [`Framing.protect`](../../Backend/Evm/Lower/Interface.lean) retains the resource frame. [`State.slotsKeepScratch`](../../Backend/Evm/Checks/Spill/State.lean) and [`State.scratchKeepsSlots`](../../Backend/Evm/Checks/Spill/State.lean) check separation in both directions.
- For the stronger **every-prefix** guarantee the EVM target sets [`Target.memoryEnd`](../../Backend/Evm/Driver.lean) to the first unreserved byte. [`assembleWithin`](../../Backend/Evm/Driver.lean) checks the complete resolved instruction stream, including custom primitives and terminal code. Each MSTORE needs a preceding literal whose full 32-byte destination fits. Jumps must land on JUMPDEST and cannot skip that literal. [`writesBelow_sound`](../../Backend/Evm/Lower/Footprint.lean) and [`Artifact.memoryFrame`](../../Backend/Evm/Driver.lean) then rule out even transient high writes on any reachable prefix, including before rollback. The check conservatively rejects computed store addresses. [`Spill.writeBoundary`](../../Backend/Evm/Checks/Spill.lean) distinguishes an exact fit, a one-byte overrun and an intervening jump target.

### How are multiple edits certified?

A [`Discover.Site`](../../Sonatina/Analysis/Discover.lean) maps the actual current term to alternatives certified against that term. [`Discover.checked`](../../Sonatina/Analysis/Discover.lean) separates proposal generation from validation. An unknown proposal contributes nothing. [`Candidate.compose`](../../Sonatina/Core/Choice.lean) uses transitivity at each test to retain the original source contract across all edits.

[`Discover.walk`](../../Sonatina/Analysis/Discover.lean) visits commands in preorder through all ten frames. [`Discover.lift`](../../Sonatina/Analysis/Discover.lean) uses [`Context.plugCongr`](../../Sonatina/Sequent/Context.lean) when supports agree. [`Discover.plug`](../../Sonatina/Analysis/Discover.lean) uses [`Context.plugThinnedCongr`](../../Sonatina/Sequent/Context.lean) to tighten covers and binder masks. A smaller support under a binder can [turn the binder into a drop](../../Sonatina/Checks/Discover.lean). An edit that still drops an external input at the root is declined. The private-write client separately supports ABI thinning.

The [local rules](../../Sonatina/Analysis/Discover.lean) cover principal reduction, unrolling, splitting a join, peeling a primitive and sinking a cut into either or both arms. [`Rule.inlineCut`](../../Sonatina/Analysis/Discover.lean) explicitly trades recomputation for a shorter live range using [`Command.anfPeel`](../../Sonatina/Sequent.lean). The default reduction still guards against duplicating primitives. [`Exchange.discover`](../../Sonatina/Analysis/Exchange.lean) checks the whole plugged program under a supplied observer. The [effectful example](../../Sonatina/Checks/Exchange.lean) distinguishes a symmetric observation, first projection and an unknown decision.

The [branch recognizer](../../Sonatina/Analysis/Fork.lean) compares typed unary operations at both ends of two Boolean arms. Each arm must use the same input and return through the head exit. Factoring the suffix uses [`Command.tailPeel`](../../Sonatina/Sequent.lean) and [`Command.factorJoin`](../../Sonatina/Sequent.lean). Hoisting a common innermost operation uses [`Command.cutCase`](../../Sonatina/Sequent.lean), including under the return join. Equal arm types alone [do not justify sharing](../../SonatinaExamples/Checks/Sharing.lean).

[`Discover.select`](../../Sonatina/Analysis/Discover.lean) caps new lowering attempts in frontier order. [`Candidate.First`](../../Sonatina/Core/Choice.lean) requires every preceding occurrence to cost strictly more than the chosen one. The original is first. [`Discover.runSelected`](../../Sonatina/Analysis/Discover.lean) gives both directions of finite-run agreement for a closed source at every initial resource and outcome. [`Pressure.runSelected`](../../SonatinaExamples/Pressure.lean) gives a confined EVM execution returning the baseline answer for any certified pool, ranking function, calldata and initial storage. The observer ignores the placement coordinate. [`Lower.compilePureSpilling`](../../Backend/Evm/Lower/Pure.lean) must independently justify the code and gas ceiling for the chosen policy. See the [finite comparison](../../ROADMAP.md#3-test-the-sequentialization-hypothesis).

### What reaches the selected program?

For [`Lower.compileWith`](../../Backend/Evm/Lower/Pure.lean), assume a pure, acyclic command returning one base word, a verified loader and verified primitive implementations. If lowering and assembly succeed, [`Lower.compileWith_sound`](../../Backend/Evm/Lower/Pure.lean) proves for every calldata and initial storage that the emitted opcodes start at instruction zero with an empty stack and memory and zero active words, terminate within the computed gas bound, return the 32-byte big-endian encoding of the result of [`Command.runPure`](../../Sonatina/Sequent.lean), and leave storage unchanged. This theorem concerns [`Machine.Ends`](../../Backend/Evm/EvmMachine.lean) in the local opcode model. The stronger [`Program.confined`](../../Backend/Evm/Lower/Pure.lean) gives the same execution with no permitted storage or log operations. [`Modular.asymmetricNoStorage`](../../Backend/Evm/Checks/Typed.lean) rules out a storage access after any prefix of the compiled conditional.

The [four sharing candidates](../../ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) arise from [`Sharing.alternatives`](../../SonatinaExamples/Sharing.lean). Their reference equalities are [`Sharing.reuseCorrect`](../../SonatinaExamples/Sharing.lean), [`Sharing.tailCorrect`](../../SonatinaExamples/Sharing.lean) and [`Sharing.sharedCorrect`](../../SonatinaExamples/Sharing.lean).

[`Driver.Target.prepare`](../../Sonatina/Driver.lean) lowers each proposal and calls the target’s emitter. Successful emission yields a [`Driver.Artifact`](../../Sonatina/Driver.lean) tying the code and measurements to that lowering. [`Artifact.ready`](../../Sonatina/Driver.lean) identifies the cached code with the compiler output. [`Driver.Target.admit`](../../Sonatina/Driver.lean) requires agreement with the baseline’s own source. A failed compilation has no price ([`Driver.failedUnselectable`](../../Sonatina/Driver.lean)). A [two-operand target](../../Sonatina/Checks/Driver.lean) tests both failure points independently of the EVM.

[`Typed.Driver.Target.asTarget`](../../Backend/Evm/Driver.lean) specializes emission to EVM assembly and records byte size, peak stack and gas. [`Artifact.encodedBytes`](../../Backend/Evm/Driver.lean) relates the size objective to the actual encoding. [`Sharing.runSelected`](../../SonatinaExamples/Sharing.lean) transfers the chosen certificate to execution. [`Sharing.selectedWord`](../../SonatinaExamples/Sharing.lean) bounds the result below the word modulus.

[`Driver.Reject`](../../Sonatina/Driver.lean) records a root-to-site list of [`Driver.Locus`](../../Sonatina/Driver.lean) positions and a target-specific reason. [`Lower.compileToExcept`](../../Backend/Evm/Lower/Compile.lean) and [`Lower.compilePlacedExcept`](../../Backend/Evm/Lower/Spill.lean) distinguish unsupported primitives from stack routing and spill failures. [`assembleExcept`](../../Backend/Evm/Typed.lean) reports whole-fragment failures at the empty path. A peak over 1,024 words fails even when the callee alone fits ([`Typed.stackRejected`](../../Backend/Evm/Checks/Typed.lean)).

[`Block.bypass`](../../Backend/Evm/Lower/Block.lean) removes an import when the body neither jumps nor falls through to it. [`reachedPC`](../../Backend/Evm/Lower/Block.lean) bounds every reached instruction index by the code length. Assigning the unused head a target one beyond that bound rules out a transfer to the handler. For the stack simulation, [`Sequent.noHead`](../../Sonatina/Sequent/Unused.lean) can also exclude the source exit before a layout exists. [`Spill.liveUnsupported`](../../Backend/Evm/Checks/Spill.lean) reports the same operation when its handler is reachable.

A stack-only shuffle can exceed DUP and SWAP reach. The caller bounds the search and chooses immediate widths. [`Lower.widthFailure`](../../SonatinaExamples/Checks/Lower.lean) rejects a far branch at PUSH1 and [`Lower.wideEnough`](../../SonatinaExamples/Checks/Lower.lean) accepts it at PUSH2. An alternative with the wrong arm assembles successfully ([`wrongArmAssembles`](../../SonatinaExamples/Checks/Sharing.lean)) yet fails [`wrongArmRejected`](../../SonatinaExamples/Checks/Sharing.lean).

## Which model justifies a rewrite?

[`Tests.ofModel`](../../Sonatina/Sequent/Rel.lean) turns the model relation at every input into a [candidate test](../../ARCHITECTURE.md#contextual-equivalence). [`Contexts.Divergence.spin`](../../Sonatina/Checks/Context.lean) certifies an unrolling of a loop that never exits. [`Contexts.Divergence.noResult`](../../Sonatina/Checks/Context.lean) excludes every finite result of that candidate. A terminating program fails this comparison ([`Contexts.Divergence.cannotReplace`](../../Sonatina/Checks/Context.lean)). Two divergent computations may still have different infinite request traces.

The general sequent rewrite laws hold under [`LawfulElgotModel`](../../Sonatina/Sequent.lean) at its specified relation. To turn that equation into a compiler certificate, the chosen relation must preserve the caller’s observations. For an acyclic command [`Command.evalFold`](../../Sonatina/Sequent.lean) proves that direct evaluation agrees with folding the free request tree for the same interpretation of data. It compares results in the target relation. It does not equip an arbitrary observer with an invariance proof.

- **Finite outcomes.** [Loop execution](sequents.md#which-loop-outcomes-count) compares returns and stops. For pure acyclic terms [`Command.runPureEq`](../../Sonatina/Sequent/Rel.lean) recovers equality of results. Agreement on final outcomes alone cannot transfer a trace-dependent receipt.
- **Exact requests.** [`LawfulModel.free`](../../Sonatina/Sequent.lean) compares every request and reply by [`Free.Agreement`](../../Prelude/Container/Free.lean). When the request shapes have decidable equality, [`Command.evalFree_agreement`](../../Sonatina/Sequent/Fuel.lean) recovers this exact agreement at acyclic endpoints from a law instantiated on the script machine. The empty script reports the pending request or the return value. Supplying one chosen reply and any remaining script tests the corresponding continuation ([`Script.agreement`](../../Prelude/Container/Runtime.lean)). [`Contexts.Exact.joinRequests`](../../Sonatina/Checks/Context.lean) applies the test to reassociation of three reads. The heap lowering preserves this agreement ([`Command.lowerAgreement`](../../Sonatina/Sequent/Heap.lean)). Access evidence still refers to the whole sequence.
- **Effect order.** [`LawfulModel.Commutes`](../../Sonatina/Sequent.lean) quantifies over all result types and continuations at the given operands. In the two-region check ([`Regions.schedule`](../../Sonatina/Checks/Sequent.lean)), pointwise equality of the returned values and final state permits exchanging distinct cells. [`Regions.alias`](../../Sonatina/Checks/Sequent.lean) refutes the premise for conflicting writes. Even distinct cells give different request orders ([`Regions.traceOrder`](../../Sonatina/Checks/Sequent.lean)). State equality alone cannot transport a receipt for every intermediate access.
- **Private writes.** Removing a store changes the request tree. [`Storage.tests`](../../SonatinaExamples/Storage/Source.lean) compares the return and each final slot on admitted inputs. Each candidate must also run successfully on the sent heap alone ([`Storage.Safe`](../../SonatinaExamples/Storage/Source.lean)). These obligations allow different numbers of requests.

### How is a request verified?

The [pure cut rule](#verifying-a-pure-cut) chooses a producer admission before receiving an answer. [`FreeDep`](../../Prelude/Container/Verified.lean) repeats that choice at each request of a free computation. For a request \(q\) with continuation \(k\), request specification \(S\) and result requirement \(Q\), [`FreeDep.parts`](../../Prelude/Container/Verified.lean) exposes the same [`DepPoly.act`](../../Prelude/Container/Section.lean) as at the cut.

$$
\sum_{a:S.\mathrm{Pre}(q)}
\prod_{b:\mathrm{Pos}(q)}
\bigl(S.\mathrm{Post}(q,a,b)\to
\mathrm{FreeDep}(S,Q,k(b))\bigr).
$$

The next admission can depend on the reply and its evidence. At a leaf returning \(z\), the verifier supplies \(Q(z)\). [`FreeDep.run`](../../Prelude/Container/Verified.lean) uses the provider’s proof to recover that witness at the actual result.

For storage, [`Free.thread`](../../Prelude/Container/Runtime.lean) pairs each request with the current heap. [`FixedProvider.along`](../../Prelude/Container/Verified.lean) keeps the admission from [`Heap.outside`](../../Sonatina/Resources/HeapMachine.lean), which requires the key to be absent from the retained frame, and restricts replies to those of the heap machine. [`Storage.access`](../../SonatinaExamples/Storage/Source.lean) establishes those admissions on the whole heap from the caller’s split and success on the sent part. [`Storage.verifySelected`](../../SonatinaExamples/Storage/Source.lean) uses [`FixedProvider.withResult`](../../Prelude/Container/Verified.lean) to combine them with the source receipt transported to the candidate’s result. The [target proof](#how-do-access-permissions-compose) separately checks each storage instruction in the selected assembly.

## Verifying loops and aborts

A loop can make an unbounded number of requests. Its proof supplies an invariant for **one round**. Each back edge must re-establish that invariant for the next value and machine state. Each break must establish the caller’s postcondition.

The judgments [`Command.Verify`](../../Sonatina/Sequent/Verify.lean) and [`Consumer.Verify`](../../Sonatina/Sequent/Verify.lean) take the same [`DepPoly`](../../Prelude/Container/Section.lean) specification \(r\) as [`FreeDep`](../../Prelude/Container/Verified.lean) over the [runtime interface](../../Prelude/Container/Runtime.lean). The caller chooses a family \(Q\) of receipts indexed by the final outcome.

```text
Command.Verify  ops r tot Q d ρ   s
Consumer.Verify ops r tot Q k ρ x s
```

The Boolean `tot` selects the verification obligation. It does not change the command or its evaluation. A partial derivation (`false`) suffices to recover a receipt from a supplied finite run. A total derivation (`true`) must also establish that a run exists. [`Command.Verify.weaken`](../../Sonatina/Sequent/Verify.lean) forgets the termination guarantee.

Each judgment fixes the pure operations, environment \(\rho\) and initial state \(s\). A consumer also receives a value \(x\). A cut projects the producer and consumer inputs through its cover and verifies the consumer at the computed value. A case projects the inputs of the selected arm. [`Consumer.Verify.caseSum`](../../Sonatina/Sequent/Verify.lean) gives each arm its payload and the equation identifying the selected injection. A jump supplies the receipt for that exact exit and payload.

| Rule | Required evidence |
| --- | --- |
| `perform` | Choose an admission for the operation, argument and current state. For each permitted stop, use its postcondition to supply the stop receipt. For each permitted reply and next state, use their postcondition to verify the consumer. |
| `join` | Choose a contract `Mid a t` for the bound exit. Verify the body against `StepPost Mid Q`, then verify the handler for every value \(a\), state \(t\) and witness of the contract. |
| `loop` (partial only) | Choose `Inv a t` and establish it at the initializer and \(s\). Given any witness at loop entry, verify the body with its fixed capture environment against `StepPost Inv Q`. |
| `loopCount` (either index) | Choose `Inv n a t` and an initial rank. Each repeat at rank \(m\) supplies a [`Prev`](../../Sonatina/Sequent/Verify.lean) witness consisting of a rank \(j < m\) and the invariant at \(j\). Breaks and stops supply \(Q\) directly. |

The same exit rule serves both binders. [`StepPost`](../../Sonatina/Sequent/Verify.lean) demands the local contract at the head exit, passes the remaining exits to \(Q\) with their payload and state, and passes a stop directly to \(Q\) without a state. An operation with an empty reply type still needs an admission and a proof for its permitted stops. [`Consumer.Verify.absurd`](../../Sonatina/Sequent/Verify.lean) discharges the vacuous reply premise in [`LoopFrame.verifyRollback`](../../Sonatina/Checks/LoopFrame.lean).

[`Command.Verify.mapQ`](../../Sonatina/Sequent/Verify.lean) converts each final receipt from \(Q(o)\) to \(Q'(o)\). [`Command.Verify.mapSpec`](../../Sonatina/Sequent/Verify.lean) takes a [`DepPoly.Map`](../../Prelude/Container/Section.lean) from \(r\) to \(r'\). It translates admissions forward and reply evidence backward, so a machine implementing \(r'\) can discharge the original obligations. Both operations retain the join contracts and loop invariants. [`Command.Verify.raise`](../../Sonatina/Sequent/Verify.lean) uses the same traversal to lift the stored contracts when the new receipt lives in a larger universe.

### What does a finite run recover?

Given [`Evidence`](../../Prelude/Container/Section.lean) that a machine \(m\) implements \(r\), [`Command.Verify.run`](../../Sonatina/Sequent/Verify.lean) consumes a [finite relational run](sequents.md#which-loop-outcomes-count) and produces a witness of \(Q\) at its **actual** outcome.

```text
h             : Command.Verify ops r tot Q d ρ s
ev            : Evidence r m
path          : d.eval (ElgotModel.rel m ops) ρ s out
h.run ev path : Q out
```

At each request `ev` supplies the proof for the chosen admission and the machine’s reply. At each back edge [`Loop.elim`](../../Prelude/Relation.lean) passes the renewed invariant to the rest of the run. This is partial correctness. A proof of the invariant alone gives no termination bound.

Given a total derivation, [`Command.Verify.total`](../../Sonatina/Sequent/Verify.lean) and [`Consumer.Verify.total`](../../Sonatina/Sequent/Verify.lean) compute the dependent triple of outcome, finite run and receipt. Strict descent bounds the number of repeats of that loop. A successful stop may be a revert. The receipt specifies which kinds of stops are allowed. [`Contexts.Divergence.noTotal`](../../Sonatina/Checks/Context.lean) rules out total verification of the divergent candidate for any specification implemented by the test machine.

For an acyclic command, [`Command.Verify.ofFreeDep`](../../Sonatina/Sequent/Verify.lean) embeds a proof for the threaded free computation at `tot = true`. [`Command.freePath`](../../Sonatina/Sequent/Verify.lean) applies total execution to the graph of the provider to obtain a run at exactly the free interpreter’s result. At a join, [`FreeDep.toDemand`](../../Prelude/Container/Verified.lean) splits the proof at each return of the prefix. A return to the handler carries the proof of that handler at the returned value and state. This gives the join contract.

Take any relational run ending at the free interpreter’s result. [`Command.Verify.run_ofFreeDep`](../../Sonatina/Sequent/Verify.lean) identifies the recovered receipt with the one computed by [`FreeDep.run`](../../Prelude/Container/Verified.lean) under the same provider evidence. For example, [`LoopFrame.freeTwice`](../../Sonatina/Checks/LoopFrame.lean) can attach an arbitrary ticket to the proof of two writes connected by a join. [`LoopFrame.exactTag`](../../Sonatina/Checks/LoopFrame.lean) recovers the chosen ticket. Reading the final cell alone would leave that choice unknown.

Conversely, [`Command.Verify.toFreeDep`](../../Sonatina/Sequent/Verify.lean) and [`Consumer.Verify.toFreeDep`](../../Sonatina/Sequent/Verify.lean) project either kind of derivation at acyclic syntax. [`Command.Verify.run_toFreeDep`](../../Sonatina/Sequent/Verify.lean) proves that executing the projection returns the same witness as executing the given proof on a path to that outcome. [`LoopFrame.roundTrip`](../../Sonatina/Checks/LoopFrame.lean) checks both conversions on the joined writes. The equality concerns receipts, without requiring proof trees to be identical.

`Mid`, `Inv` and \(Q\) share one universe level \(q\) across nested joins and loops. The direct embedding needs room at this level for the handler’s `FreeDep` proof. The bound depends on the request and reply types, runtime, stop, admission and postcondition levels. It is independent of the number of binders.

For a smaller \(Q\), [`Command.Verify.ofFreeDepLift`](../../Sonatina/Sequent/Verify.lean) applies `ULift` to the receipt type once at the embedding boundary. [`Command.Verify.run_ofFreeDepLift`](../../Sonatina/Sequent/Verify.lean) proves that projecting the recovered witness with `.down` gives exactly the original receipt. [`Universes.embedReceipt`](../../Sonatina/Checks/Universes.lean) exercises this case.

### How do providers share a runtime?

[`Machine.copair`](../../Prelude/Container/Runtime.lean) dispatches by request tag on one state carrier. The selected provider's updates are visible to the next request, including a different tag ([`Providers.shared`](../../PreludeTests/Frame.lean)). [`DepPoly.sigmaRuntime`](../../Prelude/Container/Runtime.lean), [`Evidence.copair`](../../Prelude/Container/Runtime.lean) and [`Machine.Local.copair`](../../Prelude/Container/Frame.lean) dispatch the specification, evidence and locality proof along the same tag. This adapts Aberlé’s binary sum of dependent Mealy machines ([§6.1, Proposition 6.3](https://arxiv.org/pdf/2604.01303v1)) to explicit shared state.

[`Machine.mapStop`](../../Prelude/Container/Runtime.lean) renames stops. The [dependent specification](../../Prelude/Container/Runtime.lean) retains the original stop and receipt even when two tags coalesce ([`Providers.stopReceipt`](../../PreludeTests/Frame.lean)). [`Machine.Local.mapStop`](../../Prelude/Container/Frame.lean) requires every bad stop to remain bad.

### How does the frame survive a back edge?

Given `σ : PRSA.Sep sent frame whole` and `f : F frame`, [`Command.Verify.frame`](../../Sonatina/Sequent/Verify.lean) verifies the same command on the whole state under [`DepPoly.frame`](../../Prelude/Container/Frame.lean).

```text
h           : Command.Verify ops r tot Q d ρ sent
h.frame σ f : Command.Verify ops (r.frame F) tot (Framed Q frame) d ρ whole
```

At a join or back edge the lifted contract carries the new owned state, its split from the **same frame**, and the original contract on the owned part. If states live in `Type u`, this puts the lifted contract in `Type (max u q)` ([`Universes.verifyFramed`](../../Sonatina/Checks/Universes.lean)). [`Container.Framed`](../../Prelude/Container/Frame.lean) gives the corresponding split on return. A stop carries only the stop receipt.

Under the saturated specification `r.frame (fun _ => PUnit)`, [`Command.Verify.frameIn`](../../Sonatina/Sequent/Verify.lean) combines two frame extensions and returns to the same specification. [`Consumer.Verify.twice`](../../Sonatina/Sequent/Verify.lean) routes the first step's continue exit to a second step under the same invariant. The resulting receipts count writes on both [normal completion](../../Sonatina/Checks/LoopFrame.lean) and rollback ([`LoopFrame.doubleSuccess`](../../Sonatina/Checks/LoopFrame.lean), [`LoopFrame.doubleRollback`](../../Sonatina/Checks/LoopFrame.lean)). [`Command.Verify.trivial`](../../Sonatina/Sequent/Verify.lean) admits every request and requires only a unit receipt.

The provider has a separate obligation. [`Evidence.frame`](../../Prelude/Container/Frame.lean) requires machine locality and proof that each admitted request’s postcondition excludes every stop classified as bad. [`LoopFrame.framedEvidence`](../../Sonatina/Checks/LoopFrame.lean) discharges both premises. An unowned write can fault on a small heap and succeed on the whole heap. Treating that fault as a clean revert would invalidate the lift.

Consider a countdown from three with one owned cell `false ↦ 9` and a caller cell `true ↦ 77`. While the counter is positive, each round writes its predecessor to the owned cell. The [`LoopFrame.Progress`](../../Sonatina/Checks/LoopFrame.lean) invariant tracks the cell and maintains `remaining + writes = 3`. [`LoopFrame.threeCounts`](../../Sonatina/Checks/LoopFrame.lean) recovers `false ↦ 0` and `true ↦ 77` on normal return, and a count of three writes on both normal return and clean revert. A write to the caller cell before reverting fails at the admission step ([`LoopFrame.noFrameWrite`](../../Sonatina/Checks/LoopFrame.lean)) even though the final heap would be hidden.

The request and invariant rules draw on C. B. Aberlé, [*Compositional Program Verification with Polynomial Functors in Dependent Type Theory*](https://arxiv.org/pdf/2604.01303v1#page=8), arXiv:2604.01303v1 (2026), §5.2 on dependent free computations and [§§6.1–6.2](https://arxiv.org/pdf/2604.01303v1#page=10) on machine evidence and state invariants. Sonatina applies these ideas to closed sequent loops with multiple exits, explicit stops and a retained frame.

## Private writes

Consider three runtime addresses \(i,j,k\). The program stores a high tag at \(i\), loads a tag from \(j\), stores a low tag at \(k\) and returns the loaded tag. The observer also inspects the final contents of \(i\).

```text
store (i, high)
x ← load j
store (k, low)
return x
```

On a heap initially containing the low tag at every address, **the first store can be removed exactly when** \(i=k\) and \(i\ne j\). The final cell forces the overwrite. The returned tag forces the read to be disjoint. [`Dynamic.aliasCriterion`](../../Sonatina/Checks/PrivateWrite.lean) proves both directions for arbitrary natural-number operands. It uses the original covers to read three open inputs.

The observer matters. With all three addresses equal, the returned tag changes, so the selector retains the original at every cost ([`Dynamic.aliasRejected`](../../Sonatina/Checks/PrivateWrite.lean)). An observer of the final cell alone permits deletion on that same input ([`Dynamic.weakerObserver`](../../Sonatina/Checks/PrivateWrite.lean)). A compiler must justify the chosen observer from its caller’s contract.

### What can the continuation distinguish?

[`PrivateWrite.recognize`](../../Sonatina/Analysis/PrivateWrite.lean) projects a chosen [`StoreCap`](../../Sonatina/Dialects/KVStorage.lean) and decodes its operands. [`PrivateWrite.Lowering`](../../Sonatina/Analysis/PrivateWrite.lean) requires that every recognized operation becomes precisely that heap request followed by the translation of the actual continuation. The generic search can run before the semantic proof is supplied.

1. [`PrivateWrite.find`](../../Sonatina/Analysis/PrivateWrite.lean) follows the bodies of joins to find a leading store. The resulting [`PrivateWrite.Site`](../../Sonatina/Analysis/PrivateWrite.lean) records how to plug in a [`PrivateWrite.StoreRule`](../../Sonatina/Analysis/PrivateWrite.lean). Reinstalling [`PrivateWrite.write`](../../Sonatina/Analysis/PrivateWrite.lean) reconstructs the original syntax. [`PrivateWrite.skip`](../../Sonatina/Analysis/PrivateWrite.lean) keeps only the continuation’s support via [`Cover.thinRight`](../../Sonatina/Binding.lean). It delivers unit directly, returning the body alone if the reply was discarded. Rebuilding a join takes the union with its handler’s support ([`PrivateWrite.keptByHandler`](../../Sonatina/Checks/PrivateWrite.lean)).
2. [`Site.lower`](../../Sonatina/Analysis/PrivateWrite.lean) identifies the actual first request and its residual computation \(K\), including any enclosing handlers. Let the operands evaluate to key \(i\) and cell \(v\). For a whole heap \(t\) containing \(i\), [`PrivateWrite.Need`](../../Sonatina/Analysis/PrivateWrite.lean) requires

$$
O(\mathrm{run}(K,t[i\mapsto v])) = O(\mathrm{run}(K,t)).
$$

   If the key is absent, the left side observes the machine’s unit trap. The observer \(O\) can inspect the exit occurrence, payload, ordered publications and returned heap. A state-bearing halt returns through an outer exit. A trap exposes neither the heap nor earlier publications.
3. [`Site.exactNeed`](../../Sonatina/Analysis/PrivateWrite.lean) identifies the full obligation with observation agreement **and** successful execution of the replacement on the sent heap alone. Both must hold on every admitted input. A changed read can redirect execution into a previously unreachable part of the caller’s frame.
4. [`PrivateWrite.select`](../../Sonatina/Analysis/PrivateWrite.lean) takes a caller’s optional decision about the discovered site. Only a positive answer admits a replacement. Refutation, uncertainty and a search miss all keep the source. The site retains two functions, one to refill the hole and one to recover the operands from an environment. The proof fields erase. Only acceptance invokes the refill function. The heap fixture checks its condition on the host. The [EVM client](#when-may-the-evm-compiler-delete-the-first-store) implements both host admission and an on-chain guard.

### How can a caller discharge the obligation?

[`PrivateWrite.Overwrites`](../../Sonatina/Analysis/PrivateWrite.lean) follows each intervening load at its actual address, requires disjointness from the first store and continues with the reply from that heap. An absent load traps on both paths. At the next store it requires equal addresses. The calculation follows the chosen case arm and the exits taken through joins. [`PrivateWrite.throughLoads`](../../Sonatina/Analysis/PrivateWrite.lean) proves sufficiency for observers respecting pointwise heap agreement. [`Site.byOverwrite`](../../Sonatina/Analysis/PrivateWrite.lean) applies the test to the sent and whole heaps. Exact observation agreement can also justify rewrites that fail this sufficient test.

### Which evidence reaches the winner?

Each [`PrivateWrite.Input`](../../Sonatina/Analysis/PrivateWrite.lean) supplies an environment and a split into sent heap and caller frame. [`PrivateWrite.Safe`](../../Sonatina/Analysis/PrivateWrite.lean) requires the source and every admitted alternative to succeed on the sent heap alone. [`PrivateWrite.rejoin`](../../Sonatina/Analysis/PrivateWrite.lean) recovers the same frame on return. [`PrivateWrite.access`](../../Sonatina/Analysis/PrivateWrite.lean) uses [`Heap.avoids`](../../Sonatina/Resources/HeapMachine.lean) to exclude reads and writes of retained keys at every step. If the caller further splits the frame, [`Heap.protects`](../../Sonatina/Resources/HeapMachine.lean) uses the two splits to give the same request-by-request guarantee for the protected subheap ([`HiddenRead.protectedSubheap`](../../Sonatina/Checks/StateSeparation.lean)).

[`Candidate.choose`](../../Sonatina/Core/Choice.lean) includes the original and keeps it on a tie. For any cost function and certified pool, [`PrivateWrite.verifySelected`](../../Sonatina/Analysis/PrivateWrite.lean) transports the receipt indexed by the source observation to the winner’s own access proof. [`PrivateWrite.runSelected`](../../Sonatina/Analysis/PrivateWrite.lean) recovers exactly that receipt at the fixed machine.

| Check | Result |
| --- | --- |
| [`PrivateWrite.constants`](../../Sonatina/Checks/PrivateWrite.lean) | Closed operands permit deletion. An unknown decision retains the original. |
| [`PrivateWrite.eliminates`](../../Sonatina/Checks/PrivateWrite.lean) | The stores share one open address. A write penalty selects deletion. For every ranking, both runtime values and every address, the second value and nonempty frame survive ([`PrivateWrite.selected`](../../Sonatina/Checks/PrivateWrite.lean)), as does the ticket ([`PrivateWrite.recorded`](../../Sonatina/Checks/PrivateWrite.lean)). |
| [`Dynamic.throughLoad`](../../Sonatina/Checks/PrivateWrite.lean) | A disjoint load permits deletion. A different final address blocks it ([`Dynamic.differentKeys`](../../Sonatina/Checks/PrivateWrite.lean)). |
| [`Branch.overwrite`](../../Sonatina/Checks/PrivateWrite.lean) | Both arms of the join handler overwrite the cell. The selected arm still supplies the final tag ([`Branch.routes`](../../Sonatina/Checks/PrivateWrite.lean)). Taking the second outer exit skips the handler and refutes deletion ([`Branch.earlyExit`](../../Sonatina/Checks/PrivateWrite.lean)). |
| [`PrivateWrite.readReturned`](../../Sonatina/Checks/PrivateWrite.lean) and [`PrivateWrite.publication`](../../Sonatina/Checks/PrivateWrite.lean) | The first tag reaches the returned payload or publication log. Both site obligations are refuted and both originals survive every ranking. |
| [`PrivateWrite.retained`](../../Sonatina/Checks/PrivateWrite.lean) | Removing the store enables a discarded read or a temporary mutation followed by restoration. The final observation agrees. The replacement violates the access proof and traps on the sent fragment. |

Discovery currently stops at other prefixes, including a preceding load or publication. General alias inference and preserving visible events on failing paths remain open. The [storage client](#from-storage-requests-to-evm-execution) applies the same rule to word-valued cells.

## From storage requests to EVM execution

[`Lower.compileRel`](../../Backend/Evm/Lower/Compile.lean) takes a pure compiler, an effect compiler, a jump width, a loader and a command returning one base word. Its [`StateProgram`](../../Backend/Evm/Lower/Program.lean) ties the closed fragment to evaluation under [`ElgotModel.rel`](../../Sonatina/Sequent/Rel.lean) at the loader’s actual input. The contract requires a [`Command.Verify`](../../Sonatina/Sequent/Verify.lean) derivation at the same input and resource as the finite source run. A normal outcome supplies a result and a new resource. A clean stop specifies revert data and has no final resource. The contract makes no prediction for a fault or for divergence.

[`Lower.compileTo`](../../Backend/Evm/Lower/Compile.lean) takes a [`ReturnCode`](../../Backend/Evm/Lower/Interface.lean) for a caller-defined ABI. [`ReturnCode.word`](../../Backend/Evm/Lower/Interface.lean) returns 32 big-endian bytes. [`Lower.compileUnit`](../../Backend/Evm/Lower/Compile.lean) ends with STOP and empty data ([`Terminal.emptyResult`](../../Backend/Evm/Checks/Typed.lean)). For an acyclic input [`Lower.compileState`](../../Backend/Evm/Lower/Pure.lean) requires a finite bound and returns the same program with evidence for that bound. [`StateProgram.soundFree`](../../Backend/Evm/Lower/Program.lean) uses [`Command.evalFree_rel`](../../Sonatina/Sequent/Fuel.lean) to admit a free-tree execution.

### What does the target machine observe?

[`CallData.word`](../../Backend/Evm/EvmCode.lean) reads 32 big-endian bytes at any offset and pads missing low bytes with zeros. [`CallData.ofWords_word`](../../Backend/Evm/EvmCode.lean) recovers each argument modulo the word size. The environment supplies the hash function. [`PlainOp.table`](../../Backend/Evm/EvmCode.lean) gives the byte, gas and stack action for arithmetic and call inputs. [`Runs.plain`](../../Backend/Evm/Steps.lean) uses that action at the stack heights indexed by [`Fragment.plain`](../../Backend/Evm/Typed.lean).

Memory is byte-addressed. A store round-trips at any offset ([`memReadWord_writeWord`](../../Backend/Evm/EvmMachine.lean)) and preserves disjoint reads ([`memReadBytes_disjoint`](../../Backend/Evm/EvmMachine.lean)). [`Machine.entry_range`](../../Backend/Evm/EvmMachine.lean) keeps bytes above the active region zero. [`RunsWith`](../../Backend/Evm/Steps.lean) relates two worlds with an upper gas bound. [`memoryGasCap`](../../Backend/Evm/Steps.lean) bounds expansion independently of previous use. Returning one word costs at most 13 gas in any world ([`runReturn`](../../Backend/Evm/Steps.lean)). [`runRevertSlice`](../../Backend/Evm/Steps.lean) charges expansion for a nonempty payload and exposes only the bytes. A normal [`Outcome`](../../Backend/Evm/EvmMachine.lean) includes the committed storage and ordered log.

### Which encoded programs refine a Cancun frame?

[`EvmBridge.endsIn_to_Ξ_full`](../../EvmBridge/Full.lean) transfers a finite [`Machine.EndsIn`](../../Backend/Evm/EvmMachine.lean) trace from PC zero, an empty stack and [`World.entry`](../../Backend/Evm/EvmMachine.lean) to one fresh frame of the [pinned Cancun oracle](../../CITATIONS.md#related-work-and-target-specifications). The theorem accepts any list of emitted opcodes. The environment must contain exactly its encoding, of length below `2^256`.

| Entry condition | Meaning |
|---|---|
| [`EnvRel`](../../EvmBridge/FullState.lean) | CALLER uses `I.source`. Call value agrees modulo the word size, calldata agrees byte for byte and the hash function agrees with the oracle's Keccak result interpreted big-endian. [`frameData_rel`](../../EvmBridge/FullState.lean) supplies these inputs for any environment. |
| [`StorageRel`](../../EvmBridge/FullState.lean) | The code owner exists. At every word-sized key its zero-defaulted slot equals the local storage value modulo `2^256`. [`accountStorage_rel`](../../EvmBridge/FullState.lean) constructs the local storage from an existing account. |
| [`PermRel`](../../EvmBridge/FullState.lean) | A static frame requires a policy excluding all stores and logs. Reads are permitted. The condition is on the allowed set, so an unnecessarily broad policy can require write permission even on a read-only path. |

**Result.** [`FullMatches`](../../EvmBridge/Full.lean) preserves exact return or revert bytes and bounds the gas debit between zero and the local sum `g`. On success it relates every owner slot, preserves [other accounts](../../EvmBridge/FullState.lean) pointwise and appends exactly the [owner-tagged logs](../../EvmBridge/FullState.lean) in order, including topics and payload bytes. Revert exposes only gas and bytes. The only alternative is `OutOfGass` with starting gas below `g`. [`endsIn_to_Ξ_full_of_gas`](../../EvmBridge/Full.lean) rules that out when the budget covers `g`.

**Why the bound suffices.** [`decode_offset`](../../EvmBridge/Code.lean) recovers the opcode and width-truncated PUSH argument. [`jump_mem_iff_scan`](../../EvmBridge/Code.lean) excludes destinations inside PUSH data. [`FullStateRel`](../../EvmBridge/FullState.lean) extends the byte PC, stack and zero-padded memory relation with the account map and log prefix. [`step_sim_full`](../../EvmBridge/FullStep.lean) uses exact costs for the core, [call environment](../../EvmBridge/Call.lean), [hash and log](../../EvmBridge/HashLog.lean) operations including memory expansion. [`sload_sim`](../../EvmBridge/Storage.lean) bounds warm and cold reads by 2,100. [`sstore_sim`](../../EvmBridge/Storage.lean) bounds writes by 22,100, enough to clear the 2,300 gas sentry. Each continuing step consumes at least one gas, so [`endsIn_sim_full`](../../EvmBridge/FullRun.lean) keeps the oracle's fuel above the remaining gas even on back edges.

**Exact core result.** If every opcode satisfies [`B1`](../../EvmBridge/Op.lean), [`endsIn_to_Ξ`](../../EvmBridge/Bridge.lean) needs no account, permission or call-data relation. [`endsIn_outOfGas_iff`](../../EvmBridge/Bridge.lean) gives an exact threshold for that trace. The [compiled branch](../../EvmBridge/Checks.lean) costs 56 gas on return and 45 on revert.

**Compiled checks.** [`compiledCredit`](../../EvmBridge/Checks/Cancun.lean) hashes the caller word, adds the first calldata word to the balance, stores and logs the result, then returns it. [`compiledRejectValue`](../../EvmBridge/Checks/Cancun.lean) reverts on nonzero call value. Both paths fit the 25,345 gas compiler bound. [`compiledStatic`](../../EvmBridge/Checks/Cancun.lean) runs a separate direct caller-indexed lookup with write permission disabled and a 2,115 gas bound.

This is a forward implication for one frame. Missing local steps, divergence, whole-transaction charges and refunds, and reverse simulation are outside its scope.

### What must an instruction implement?

- A pair evaluates its right component first. Reassociating its flipped cover with the surrounding cover lets the left component use the remaining environment beneath those words. Both components can share inputs with each other and the continuation. [`Storage.sharedKeyValue`](../../SonatinaExamples/Checks/Storage.lean) checks that storing a live word at its own address emits DUP1, DUP2, SSTORE.
- [`Lower.Runtime`](../../Backend/Evm/Lower/Interface.lean) packages a machine, its dependent specification and evidence, a relation between source resources, call environment and world, a transitive change relation, permissions and clean stops. [`Lower.Returns`](../../Backend/Evm/Lower/Interface.lean) quantifies over the call environment before the operand. It uses the request admission to justify the fragment on a successful reply. [`Lower.returning`](../../Backend/Evm/Lower/Requests.lean) supplies that admission and uses the provider's evidence to verify the continuation at the actual reply. This lets a primitive use owned scratch memory and pass its resulting world to the next request.
- [`RunsWith.sload`](../../Backend/Evm/Steps.lean) replaces a key by its word for 2,100 gas. [`RunsWith.sstore`](../../Backend/Evm/Steps.lean) consumes a key above a value for 22,100 gas with no unit slot. Both normalize the key, and [`Machine.store`](../../Backend/Evm/EvmMachine.lean) normalizes the written value. The local model charges the worst case at each step. The [storage schedule](../../CITATIONS.md#related-work-and-target-specifications) depends on access history and the original, current and new values.
- [`Reply.abort`](../../Backend/Evm/Lower/Interface.lean) carries terminal code for an empty response type and a proof of the exact revert payload. [`Terminal.abortByte`](../../Backend/Evm/Checks/Typed.lean) returns the byte at the start of the diagnostic buffer on REVERT. [`Reply.emptyRevert`](../../Backend/Evm/Lower/Interface.lean) uses two PUSH0 instructions followed by REVERT at cost 4. A reverting branch can leave the pinned handler words untouched ([`StorageLoop.noAbortCleanup`](../../SonatinaExamples/Checks/StorageLoop.lean)).

### How does an open loop lower?

[`Lower.Exits`](../../Backend/Evm/Lower/Simulation.lean) records the stack height of the enclosing captures by construction. A stack capture extends the height by the new context's width. [`Exits.pin`](../../Backend/Evm/Lower/Simulation.lean) records saved slots without increasing that height. [`Spill.Sim.iter`](../../Backend/Evm/Lower/SpillControl.lean) retains those slots across back-edges and [`Spill.joinCut`](../../Backend/Evm/Lower/SpillRequest.lean) restores them at resumption. For an enclosing stack \(F\), [`Exits.exit`](../../Backend/Evm/Lower/Simulation.lean) expects the encoded payload above the suffix of \(F\) belonging to the destination. Every skipped exit drops only its own capture prefix. [`Lower.Chunk`](../../Backend/Evm/Lower/Simulation.lean) packages a [`Block`](../../Backend/Evm/Lower/Block.lean) with a proof of its specification. [`Lower.Lowered`](../../Backend/Evm/Lower/Simulation.lean) requires the [`Implements`](../../Backend/Evm/Lower/Simulation.lean) simulation at every stack frame of the indexed height, given the corresponding verification evidence.

On the stack path, [`Lower.iterate`](../../Backend/Evm/Lower/Requests.lean) puts the initial state above the pinned capture words and the surrounding frame. Each iteration makes the body's uses of the captures available while retaining the originals. A back-edge replaces the state and keeps those originals. A break removes the captures once. A closed loop such as [`Triangle.step`](../../SonatinaExamples/Triangle.lean) has no capture overhead. [`Payloads.openLoop`](../../SonatinaExamples/Checks/Lower.lean), [`Payloads.threeWordLoop`](../../SonatinaExamples/Checks/Lower.lean) and [`Payloads.peeledStep`](../../SonatinaExamples/Checks/Lower.lean) exercise the same lowering with captured inputs, wider state and an unfolded body.

[`Placed.backLink`](../../Backend/Evm/Typed.lean) resolves the body’s head import to the **entry PC** of its own JUMPDEST. The body starts at the following instruction. The other imports retain their original addresses. A body that never jumps back needs no marker ([`StorageLoop.noBackEdge`](../../SonatinaExamples/Checks/StorageLoop.lean)).

[`Lower.iterate`](../../Backend/Evm/Lower/Requests.lean) supplies the same simulation with either an ordinary invariant or a pair consisting of the current rank and its invariant. [`Implements.iter`](../../Backend/Evm/Lower/Control.lean) passes the invariant receipt to the next iteration and follows [`Loop.elim`](../../Prelude/Relation.lean) on the finite source run. A break or revert finishes the proof at its own outcome. A continue reaches the head with the next state, then uses the proof for the remaining run at the new storage. [`Backend.Runtime.trans`](../../Sonatina/Backend/Machine.lean) composes resource changes and [`Backend.Runtime.allowedMono`](../../Sonatina/Backend/Machine.lean) brings the remaining accesses under the initial permission set. Each iteration accounts for the instructions it executes. [`Within`](../../Backend/Evm/Steps.lean) enforces a static ceiling when present. A loop removes that ceiling, while the execution still supplies a finite gas charge. Interpreter depth, source iterations and target gas are different quantities.

### How do access permissions compose?

[`Machine.ReachesIn`](../../Backend/Evm/EvmMachine.lean) checks each executed instruction of a prefix. [`Machine.EndsIn`](../../Backend/Evm/EvmMachine.lean) also checks the terminal instruction. At each step [`Machine.access`](../../Backend/Evm/EvmMachine.lean) obtains the normalized key from the actual stack when the opcode is SLOAD or SSTORE. The [`Access`](../../Backend/Evm/EvmMachine.lean) tag distinguishes these operations and LOG. [`ReachesIn.frame`](../../Backend/Evm/EvmMachine.lean) preserves every slot whose write is forbidden, and the entire log when logging is forbidden. Gas and permission evidence refer to the same execution.

The crucial rule is [`Backend.Runtime.allowedMono`](../../Sonatina/Backend/Machine.lean). For a resource change from \(s\) to \(t\), every access allowed by \(t\) must have been allowed by \(s\). This lets the compiler combine the request's prefix with the remainder of the program under one permission bound. A case carries the bound into the chosen arm. [`Implements.bind`](../../Backend/Evm/Lower/Control.lean) passes the body's resulting world and the intermediate receipt of its actual run to the join handler ([`Storage.writeThenRead`](../../SonatinaExamples/Checks/Storage.lean)) and uses the same inclusion law for the handler. An outer exit bypasses the handler. A pure step lifts to any bound by [`Runs.withWorld`](../../Backend/Evm/Steps.lean).

[`EndsIn.atReach`](../../Backend/Evm/EvmMachine.lean) follows any ordinary execution prefix using determinism. The next access must be permitted, even if a later step restores the previous value. When a bounded check is useful, [`EndsIn.toConfined`](../../Backend/Evm/EvmMachine.lean) supplies a sufficient step budget from the terminating execution. The proof needs no relationship between instruction count and execution length.

### What does a caller recover?

Given successful assembly, [`StateProgram.framed`](../../Backend/Evm/Lower/Program.lean) requires the following evidence.

1. A split of a whole resource into sent and retained parts, with the initial world refining the whole for the given call environment.
2. Verification against the runtime specification on the sent part and a finite normal run there.
3. A [`Lower.Framing`](../../Backend/Evm/Lower/Interface.lean) proof of locality, restriction to the sent part and reassembly with the same frame.

Execution starts at PC zero with an empty stack and the supplied world. [`Command.localEval`](../../Sonatina/Sequent/Rel.lean) gives a whole-resource execution with the same frame. The final world refines both resulting resources. [`EndsIn.frame`](../../Backend/Evm/EvmMachine.lean) preserves every slot with no write permission by raw pointwise equality, and the entire log when logging is forbidden. [`WordStorage.Refines`](../../Backend/Evm/Storage.lean) compares owned cells modulo the word size. Unowned cells retain even the bits above that width.

For a clean stop [`StateProgram.framedAbort`](../../Backend/Evm/Lower/Program.lean) uses [`Backend.Framing.revertsSafe`](../../Sonatina/Backend/Machine.lean) to exclude faults, lifts the stop to the whole heap and proves [`Machine.EndsIn`](../../Backend/Evm/EvmMachine.lean) with outcome `.reverted data`. The execution still checks each access before the revert. This is rollback as observed by the local machine. It exposes no post-store for comparison.

### What does a selected storage loop certify?

[`StorageLoop.count`](../../SonatinaExamples/StorageLoop/Source.lean) runs a countdown on the first calldata word. The body writes each predecessor to owned slot 0. A join receives the second word’s Boolean flag and either returns zero or reverts after the writes. The [`verify`](../../SonatinaExamples/StorageLoop/Source.lean) invariant records the remaining count, write count and current cell. A zero count leaves the original cell alone. [`StorageLoop.machine`](../../SonatinaExamples/StorageLoop/Source.lean) composes the heap and abort providers. [`StorageLoop.localMachine`](../../SonatinaExamples/StorageLoop/Source.lean) combines their locality proofs.

[`StorageLoop.tests`](../../SonatinaExamples/StorageLoop.lean) compares commands at admitted calls. Each comparison preserves the existence of a partial permission proof and the set of finite observations at a slot chosen by the test. [`StorageLoop.project`](../../SonatinaExamples/StorageLoop/Source.lean) keeps the stop or the returned exit and the cell, including absence. Determinism ties observations at different slots to one execution without function extensionality. [`StorageLoop.collapseCandidate`](../../SonatinaExamples/StorageLoop.lean) compares the countdown with a single store of zero for positive counts and no store for zero. Both paths still consult the rollback flag. The [negative check](../../SonatinaExamples/Checks/StorageLoop.lean) exposes an omitted last write. A replacement that writes the caller’s slot before reverting already fails this test ([`StorageLoop.wrongSlotRejected`](../../SonatinaExamples/Checks/StorageLoop.lean)). In [`Triangle.tests`](../../SonatinaExamples/Triangle.lean) the request contract is trivial, so model agreement alone suffices.

[`StorageLoop.certificate`](../../SonatinaExamples/StorageLoop.lean) applies [`Command.Verify.frame`](../../Sonatina/Sequent/Verify.lean) to the caller’s split. [`Evidence.frame`](../../Prelude/Container/Frame.lean) supplies the provider proof. Total verification produces a run on the owned cell. Running the framed verification on that same run lifted to the whole heap yields a receipt at the same local outcome required of every eligible program. [`StorageLoop.receipt`](../../SonatinaExamples/StorageLoop.lean) uses terminal determinism to index a [`Ticket`](../../SonatinaExamples/StorageLoop.lean) by the selected code’s actual outcome. [`StorageLoop.receiptWrites`](../../SonatinaExamples/StorageLoop.lean) recovers the number of **source writes** from this derivation. Another implementation may use fewer instructions. The receipt type itself admits a different count for the same revert ([`StorageLoop.otherCount`](../../SonatinaExamples/Checks/StorageLoop.lean)).

[`StorageLoop.runSelected`](../../SonatinaExamples/StorageLoop.lean) quantifies over the certified pool, cost, calldata, old word, disjoint caller frame and compatible initial storage. It gives a confined run and the receipt for its result, including rollback. [`writeCounts`](../../SonatinaExamples/Checks/StorageLoop.lean) recovers three writes on both paths through the selected two-round implementation.

[`StorageLoop.runRollback`](../../SonatinaExamples/StorageLoop.lean) covers a separate pool where a write to the owned cell immediately precedes REVERT. Both layouts [stay confined](../../SonatinaExamples/Checks/StorageLoop.lean). Redirecting the write to the retained slot fails [admission](../../SonatinaExamples/Checks/StorageLoop.lean). The raw code still reverts ([`unsafeReverts`](../../SonatinaExamples/Checks/StorageLoop.lean)), but the prefix reaching SSTORE refutes [`Machine.Confined`](../../Backend/Evm/EvmMachine.lean) for every fuel ([`notConfined`](../../SonatinaExamples/Checks/StorageLoop.lean)) and rules out a confined terminal run ([`noEnd`](../../SonatinaExamples/Checks/StorageLoop.lean)). The observer requires permission to write slot zero. [`StorageLoop.staticRejected`](../../SonatinaExamples/Checks/StorageLoop.lean) excludes the emitting implementation under a read-only policy.

### When may the EVM compiler delete the first store?

[`Storage.original`](../../SonatinaExamples/Storage/Source.lean) implements the [private-write example](#private-writes) with high word 1 and low word 0. The addresses \(i,j,k\) are the normalized calldata words at byte offsets 0, 32 and 64. [`PrivateWrite.find`](../../Sonatina/Analysis/PrivateWrite.lean) identifies the first request through the storage capability. [`Storage.eliminated`](../../SonatinaExamples/Storage/Source.lean) takes the discovered site’s replacement with only the continuation’s support, so the [`Storage.loader`](../../SonatinaExamples/Storage/Compiler.lean) can omit \(i\). The same [`PrivateWrite.throughLoads`](../../Sonatina/Analysis/PrivateWrite.lean) rule justifies the intervening independent read for both heap clients.

[`Storage.exactNeed`](../../SonatinaExamples/Storage/Source.lean) compares the return and every final cell over **all initial heaps**, including agreement on traps. For this observer [`Storage.aliasCriterion`](../../SonatinaExamples/Storage/Source.lean) proves the condition is exactly \(i=k \land i\ne j\). A particular heap can hide a redundant store. An all-zero heap witnesses necessity. The host checks the condition in [`Storage.compileFor`](../../SonatinaExamples/Storage.lean) and rejects either violation ([`Storage.rejects`](../../SonatinaExamples/Storage.lean)). The 17-byte deletion assumes this check. Executing an unchecked deletion can change the returned word ([`Storage.aliasDiverges`](../../SonatinaExamples/Checks/Storage.lean)) or leave the first target unchanged ([`Storage.overwriteDiverges`](../../SonatinaExamples/Checks/Storage.lean)).

[`Storage.spec`](../../SonatinaExamples/Storage/Source.lean) also requires ownership of both distinct keys and carries an admission ticket. [`Storage.admit`](../../SonatinaExamples/Storage.lean) admits a certified candidate to the cost comparison only after lowering and assembly succeed. An out-of-range branch fails at PUSH1 ([`Storage.widthRejected`](../../SonatinaExamples/Checks/Storage.lean)) even if the source certificate holds. [`Storage.runSelected`](../../SonatinaExamples/Storage.lean) ties every cost function and every pool of [`Storage.Eligible`](../../SonatinaExamples/Storage.lean) artifacts to three guarantees. The source remains available even for an empty pool.

- **Result.** The winner returns \(\mathrm{wrap256}(st(j))\). The final word at \(i\) is zero. [`Storage.finalCell`](../../SonatinaExamples/Storage/Source.lean) and the refinement relation give word agreement on owned slots. Unowned slots retain literal equality, including any bits above the word width in the backing map.
- **Access.** [`Storage.selectedProof`](../../SonatinaExamples/Storage.lean) checks source requests against [`Heap.outside`](../../Sonatina/Resources/HeapMachine.lean) along the actual provider. [`Storage.certificate`](../../SonatinaExamples/Storage/Source.lean) supplies the sequent verification. [`Storage.framedCertificate`](../../SonatinaExamples/Storage/Source.lean) retains the same request contract under a caller frame. For the target, [`Storage.executes`](../../SonatinaExamples/Storage.lean) instantiates the lowering theorem on any eligible artifact. The split ensures every permitted slot belongs to the sent heap and is absent from the frame. [`Storage.selectedAccess`](../../SonatinaExamples/Storage.lean) recovers this fact at any reached instruction. A third candidate with a branch and a join wins under a test ranking ([`Storage.branchWins`](../../SonatinaExamples/Checks/Storage.lean)) and inherits this proof ([`Storage.branchAccess`](../../SonatinaExamples/Checks/Storage.lean)). A discarded frame read and a write followed by restoration both fail the check ([`Storage.forbiddenAtMachine`](../../SonatinaExamples/Checks/Storage.lean)) despite identical final observations.
- **Receipt.** [`Storage.runVerification`](../../SonatinaExamples/Storage/Source.lean) identifies the result of running the dependent proof with the transported source witness. [`Storage.receipt`](../../SonatinaExamples/Storage.lean) uses determinism of the selected program's terminal execution to index that witness by the actual EVM return word. [`Storage.receiptTicket`](../../SonatinaExamples/Storage.lean) derives equality to the admission ticket from this transport. A different ticket can inhabit the same receipt type for the same return word ([`Storage.otherTicket`](../../SonatinaExamples/Checks/Storage.lean)). The ticket remains data in Lean and requires no runtime EVM slot.

The theorem bounds the set of addresses that can be touched. It permits differences in the number and order of accesses within that set, subject to the result contract. It covers successful admitted runs in the local opcode model. The [frame theorem](#which-encoded-programs-refine-a-cancun-frame) transfers the outcome under its entry conditions. Unowned failures and callbacks remain open.

**On-chain fallback.** [`Storage.guardedCandidate`](../../SonatinaExamples/Storage/Source.lean) preserves observations for arbitrary calldata and sparse heaps, including faults. It first tests whether the overwrite hits the original key. Only then does it test the intervening read. The Boolean result redirects control to the deletion or the intact source. [`Storage.runGuarded`](../../SonatinaExamples/Storage.lean) proves the assembled artifact returns the source word and agrees at every normalized storage slot, assuming a total EVM store and unrestricted storage access. This theorem needs no host alias test. The separate admitted theorem supplies the caller-frame and ticket guarantees.

## ERC-20 transfer

[`Erc20.transfer`](../../SonatinaExamples/Erc20/Source.lean) dispatches selector `a9059cbb`, reads the recipient and amount at offsets 4 and 36, and gets the sender from CALLER. It requires at least 68 bytes, zero call value and a canonical 160-bit recipient. It checks the sender's funds before testing for self-transfer. On the distinct-account path it checks for recipient overflow before either store. A captured [`Erc20.event`](../../SonatinaExamples/Erc20/Source.lean) handler receives both successful paths and emits one LOG3 with the event signature, sender and recipient as topics and the 32-byte amount as data.

The [providers](../../SonatinaExamples/Erc20/Source.lean) share a resource consisting of an exclusive token for the call environment, scratch space and accumulated log, and separately owned balance cells. [`Erc20.service`](../../SonatinaExamples/Erc20/Source.lean) dispatches the environment, hash, heap, log and abort machines with their specifications and evidence. [`Erc20.verifyTransfer`](../../SonatinaExamples/Erc20/Safety.lean) uses [`Command.Verify.frameIn`](../../Sonatina/Sequent/Verify.lean) to retain the balance cells while the event handler uses the token. Missing scratch authority and missing balance ownership fail the request admission ([`Checks.noScratch`](../../SonatinaExamples/Checks/Erc20.lean), [`Checks.noBalance`](../../SonatinaExamples/Checks/Erc20.lean)).

[`Erc20.hashCode`](../../SonatinaExamples/Erc20/Compiler.lean) writes the address and mapping root zero into bytes 0 through 63. KECCAK256 consumes those 64 bytes. [`Erc20.Change`](../../SonatinaExamples/Erc20/Compiler.lean) preserves memory above the scratch region and unrelated storage. The model takes its hash function from calldata. [`Erc20.Apart`](../../SonatinaExamples/Erc20/Compiler.lean) requires distinct slots for the two addresses when they differ. The theorem also assumes that both initial balances are 256-bit words. Other slots are unrestricted.

Total verification supplies the execution and excludes unowned accesses. Its safety receipt allows multiple balance outcomes. [`Erc20.transferResult`](../../SonatinaExamples/Erc20/Safety.lean) identifies the actual one by following the dispatch guards, the two owned cells and the event continuation in that execution.

Under those hypotheses [`Erc20.transferCorrect`](../../SonatinaExamples/Erc20.lean) proves [`TransferSpec`](../../SonatinaExamples/Erc20.lean) for the actual assembled opcodes, starting with empty stack, zeroed memory and an empty log. Every path has a confined execution within the compiled gas bound.

| Path | Observable outcome |
| --- | --- |
| Distinct accounts with sufficient funds and room | Debit the sender, credit the recipient, commit the event and return the word 1. All other storage is unchanged. |
| Self-transfer with sufficient funds | Preserve all balances, commit the event and return the word 1. |
| Invalid dispatch or arguments, insufficient funds or overflow | Revert with empty data. No storage or log is committed. |

[`Success.notStatic`](../../SonatinaExamples/Erc20.lean) rules out a successful call under any policy that forbids logging, even for self-transfer. The [byte sweep](../../scripts/check_evm_bytes.py) checks the emitted code independently on fixed Keccak vectors, including the order and values of each read, write and log. The theorem concerns the local opcode semantics with conservative storage charges. Instantiating the [Cancun frame theorem](#which-encoded-programs-refine-a-cancun-frame) for this client and deploying a complete token contract remain open.
