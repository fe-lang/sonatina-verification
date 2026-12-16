# What justifies changing a sequent?

A [well-typed term](sequents.md#judgments-and-rules) accounts for every free occurrence. Two such terms can still return different answers. The proof required for a replacement depends on what the caller observes.

## Verifying a pure cut

A cut connects `Producer A Γ` and `Consumer .pure A [R] Δ` to form `Command .pure [R] Θ`. Its witness `w : Split Γ Δ Θ` partitions each input environment \(\rho\) into the producer's inputs \(u\) and the inputs \(v\) retained by the consumer \(k\). Write \(I(A,\Gamma)\) for the [interface](sequents.md#execution-and-verification) with input \(\mathrm{Env}(\Gamma)\) and response \(\mathrm{Val}(A)\). The consumer and split ([`Consumer.lens`](../../Sonatina/Sequent.lean)) determine a polynomial morphism ([`Container.Hom`](../../Prelude/Container/Core.lean))

$$
L:I(R,\Theta)\longrightarrow I(A,\Gamma),
\qquad
L.\mathrm{shape}(\rho)=u,\quad
L.\mathrm{position}(\rho,x)=\mathrm{run}(k,v,x).
$$

The caller sends \(u\) to the producer. On the way back the consumer turns its answer \(x\) into the result of the command. Running the morphism ([`Consumer.runCut`](../../Sonatina/Sequent.lean)) with the producer as provider gives the same function as interpreting the cut. The interpreter partitions the environment once.

Suppose \(P\) specifies the producer and \(S\) specifies the command. The consumer premise ([`Consumer.Accepts`](../../Sonatina/Sequent.lean)) is `L.Lift S P` ([`Hom.Lift`](../../Prelude/Container/Action.lean)). For every input \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), it asks for an [`Action`](../../Prelude/Container/Action.lean) of type

$$
\sum_{a:P.\mathrm{Pre}(u)}
\prod_{x:\mathrm{Val}(A)}
\bigl(P.\mathrm{Post}(u,a,x)\to
S.\mathrm{Post}(\rho,h,\mathrm{run}(k,v,x))\bigr).
$$

This is the dependent polynomial action ([`DepPoly.act`](../../Prelude/Container/Section.lean)) of \(P\) at \(u\), with the caller's goal substituted at each possible answer. [`cutAction`](../../Sonatina/Checks/Universes.lean) checks this by definitional equality. The producer admission \(a\) must be chosen before the producer answers. The decoder can depend on the answer and on the evidence for that answer.

[`Producer.verifyCut`](../../Sonatina/Sequent.lean) is a dependent separating implication ([`PRSA.DWand`](../../Prelude/Separation.lean)). Fixing the producer \(p\) leaves an obligation for each compatible split \(w\) and consumer \(k\). The formation rule ([`Sequent.cut`](../../Sonatina/Sequent.lean)) and the uncurried proof ([`cutPost`](../../Sonatina/Checks/Universes.lean)) use the same triple \(\langle p,w,k\rangle\). [`Action.eval`](../../Prelude/Container/Action.lean) applies the decoder to the actual response and its proof under the chosen admission. The split accounts for syntactic occurrences. Ownership of runtime memory needs a separate argument.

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
| `covar .here` | For each \(x\), prove \(Q(x,x)\). |
| `muTilde d` | For each \(x\), prove \(Q(x,d[x::v])\). |
| `drop d` | Prove \(Q(x,d[v])\) for every \(x\), even if the body discards it ([`Consumer.dropRequiresAll`](../../Sonatina/Checks/Consumer.lean)). At unit this is just \(Q((),d[v])\). |
| `caseSum l r` | Give both proofs at \(v\). Use \(Q(\mathrm{inl}(x),z)\) for the left payload \(x\) and \(Q(\mathrm{inr}(y),z)\) for the right payload \(y\), where \(z\) is the arm's result. |
| `split d` | For each \(x,y\), prove \(Q((x,y),d[x::y::v])\). |

[`Consumer.atInput`](../../Sonatina/Analysis/Consumer.lean) takes this evidence and an offered \(x\) to a proof of \(Q(x,\mathrm{run}(k,v,x))\). [`Consumer.ofInputs`](../../Sonatina/Analysis/Consumer.lean) takes a proof for every input back to the generated obligations. Starting from a pointwise proof and selecting an input after this translation recovers the same witness ([`Consumer.atInput_ofInputs`](../../Sonatina/Analysis/Consumer.lean)) at that input. The relation can carry data.

For a cut, [`Consumer.Requirements`](../../Sonatina/Analysis/Consumer.lean) partitions the environment with the term's split. For each \(\rho,h\) it asks for one producer admission \(a\) and generates the obligations at \(v\) with

$$
Q(x,r) = P.\mathrm{Post}(u,a,x) \to S.\mathrm{Post}(\rho,h,r).
$$

[`Consumer.toAccepts`](../../Sonatina/Analysis/Consumer.lean) turns this evidence into the semantic cut premise. [`Consumer.ofAccepts`](../../Sonatina/Analysis/Consumer.lean) goes back. Both preserve the choice of \(a\). Lean checks recovery of the postcondition witness ([`recoverPost`](../../Sonatina/Checks/Universes.lean)) at the actual producer result, with independent universes for the two contracts' admissions and postconditions.

The scope of \(a\) matters. Suppose one admission guarantees a zero payload on the left and the other guarantees it on the right. Neither admission covers both arms ([`Admissions.noShared`](../../Sonatina/Checks/Consumer.lean)), so `Requirements` fails for that contract. Yet every pure supplier satisfying it ([`Admissions.forEverySection`](../../Sonatina/Checks/Consumer.lean)) yields zero after the consumer discards the tag. Both postconditions hold at the same answer. Regrouping producer evidence ([`Admissions.regroup`](../../Sonatina/Checks/Consumer.lean)) lets the same cut ([`Admissions.verifyTogether`](../../Sonatina/Checks/Consumer.lean)) use both. This relies on a single pure answer. The [counterexample for permissions](../notes/prototype-audit.md#two-admissions-for-one-pure-result) shows why this conversion cannot authorize an effectful request. In general different caller admissions can require different choices ([`Admissions.perAdmission`](../../Sonatina/Checks/Consumer.lean)). The generated obligations characterize the given cut premise. Refuting that premise alone provides no distinguishing execution.

For small offered types, [`Consumer.decideFinite`](../../Sonatina/Analysis/Consumer.lean) takes a decision procedure for each \(Q(x,r)\) and returns evidence or a refutation of the generated obligation. It holds \(v\) fixed and stops at the first failed arm. Enumerating all combinations of offered fields and retaining their witnesses can cost exponential time and space.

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

If the caller can retain any two tags, the same flag can arrive with unequal fields. Hence the producer must always choose left ([`Hole.onlyLeft`](../../Sonatina/Checks/Hole.lean)). A producer that consumes the flag and returns left ([`Hole.alwaysLeft`](../../Sonatina/Checks/Hole.lean)) meets the unrestricted demand. This preserves first projection. Eliminating the flag input itself is a different transformation.

## Refilling a command

Fix a command \(d:\mathrm{Command}\,\mathrm{pure}\,[R]\,\Gamma\) and a [dependent specification](sequents.md#execution-and-verification) \(S\) on its environments and results. [`Command.refill`](../../Sonatina/Sequent.lean) requires four pieces of data.

1. A factorization ([`Hole.Factor`](../../Sonatina/Core/Hole.lean)) with a context \(K:X\to\mathrm{Command}\,\mathrm{pure}\,[R]\,\Gamma\), an original filler \(x_0:X\) and evidence \(K(x_0)=d\).
2. A proposed filler \(x:X\).
3. For every environment \(\rho\) and admission \(h:S.\mathrm{Pre}(\rho)\), evidence that running \(K(x_0)\) and \(K(x)\) in \(\rho\) gives equal results of type R.
4. Evidence of \(d \models S\).

The rule [pulls the tests back through the context](../../ARCHITECTURE.md#pulling-observations-back-through-a-context). It uses reconstruction and result equality to transport the original postcondition at the same \(\rho\) and \(h\). The result is evidence of \(K(x) \models S\).

In the tensor example ([`Hole.factor`](../../Sonatina/Checks/Hole.lean)) the pass supplies the hole at the body of `split`. For the replacement that exchanges the fields, take \(Q(p,r)\) to mean \(f(p)=f(r)\). The generated obligation reduces to \(f(x,y)=f(y,x)\) for all \(x,y\). This is sufficient ([`Hole.exchange`](../../Sonatina/Checks/Hole.lean)) and necessary ([`Hole.necessary`](../../Sonatina/Checks/Hole.lean)) for this factorization with all inputs admitted. A sum of labels ([`Hole.swapped`](../../Sonatina/Checks/Hole.lean)) passes even for unequal fields. That agreement licenses a candidate for this observer. Transporting arbitrary postconditions requires equality of the whole pair, as in [`equalInputs`](../../Sonatina/Checks/Hole.lean).

## Eliminating a nested exchange

[`Exchange.find`](../../Sonatina/Analysis/Exchange.lean) searches a command returning \(A \otimes A\). It follows zero or more cuts whose consumer is a case with a right arm of the form `drop body` at unit. At the final cut it recognizes a consumer that splits the incoming pair and returns the two bound occurrences in reverse order. The split witnesses distinguish the occurrences even when every input has the same type.

The hole is the whole exchanging consumer. [`Site.factor`](../../Sonatina/Analysis/Exchange.lean) reconstructs the input with [`Exchange.swap`](../../Sonatina/Analysis/Exchange.lean) in that hole. Plugging `covar` instead sends the pair straight to the result. This preserves the producer's own ordering ([`Rewrite.keepProducerOrder`](../../Sonatina/Checks/Exchange.lean)). It needs no substitution for bound variables and builds no identity substitution for unrelated inputs.

The same traversal derives a relation \(H(\rho,z)\) describing which pair reaches the hole. At each cut let \((u,v)\) be the partition of \(\rho\) given by its split.

| Cut | Condition for reaching the hole with \(z\) |
| --- | --- |
| Pair supplier \(p\) at the exchange | \(p(u)=z\) |
| Tag producer \(p\) with a right subtree \(r\) | \(p(u)=\mathrm{inr}(()) \land H_r(v,z)\) |

For every filler, [`Site.visit`](../../Sonatina/Analysis/Exchange.lean) identifies the whole result with the filler's answer on a reached pair. [`Site.cover`](../../Sonatina/Analysis/Exchange.lean) accounts for every input, including those where every filler gives the source result. Thus the exact obligation ([`Site.Need`](../../Sonatina/Analysis/Exchange.lean)) for admission \(D\) and observer \(f\) is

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

On Lean 4.29, macOS arm64, the five-run median times across these fixtures ranged from 303 to 449 µs per search batch, 241 to 358 µs for reconstruction and 256 to 355 µs for certified reconstruction. Counts include the harness and measure small allocations with `IO.getNumHeartbeats`. Increasing the shared left arm from 1 to 1,024 wrappers left counts unchanged. Pointer checks found the original sibling at every rebuilt level and distinguished fresh controls.

The runtime retains a plug closure and the syntax data needed to rebuild the path. The reachability predicate, equations and symmetry proof erase. The timings include constructing a certified term given that proof. They exclude Lean elaboration, proof search and the caller's cost function. Both descent and reconstruction use stack space with nesting depth. The largest measured depth is 512.

## Conditional returns from runtime operands

Consider `if word0 then return word2 else return word1`. Calldata at byte offsets 0, 32 and 64 supplies a flag and two independent operands. [`Runtime.Source.eval`](../../SonatinaExamples/Branch/Runtime.lean) tests the flag modulo \(2^{256}\) for zero and returns the selected word modulo \(2^{256}\). Either arm can also name the same operand as the other.

### Which occurrence supplies the load?

The word type \(W\) ([`Runtime.word`](../../SonatinaExamples/Branch/Word.lean)) uses eight tensor doublings of \(1 \oplus 1\), high half first. [`Runtime.unpack_pack`](../../SonatinaExamples/Branch/Word.lean) proves that interpreting a packed input recovers its full machine word. The codec supplies the semantics of the open inputs. Code generation moves a word with one load.

The command ([`Runtime.Term`](../../SonatinaExamples/Branch/Runtime.lean)) has inputs \([W, 1 \oplus 1, W]\) and one exit \([W \otimes W]\). The outer cut routes the middle input to the flag producer. Each arm retains both operands and returns a pair. The caller observes the first field, so each arm uses both linear inputs even when the caller needs only one.

For this source, the initial IR ([`Runtime.initial`](../../SonatinaExamples/Branch/Runtime.lean)) has the following two routes.

| Arm | Pair supplier | Consumer | Observed offset |
| --- | --- | --- | ---: |
| Zero | \((x,y)\) | Return the pair | 32 |
| Nonzero | \((x,y)\) | Split and return \((y,x)\) | 64 |

The rewrite ([`Runtime.reduced`](../../SonatinaExamples/Branch/Runtime.lean)) flips the supplier's split and replaces the exchanging consumer with `covar`. [`Runtime.fuse`](../../SonatinaExamples/Branch/Runtime.lean) proves equality of the whole pair by [`Split.partitionFlip`](../../Sonatina/Binding.lean). This explains why the rewrite works for unequal operands. [Removing the exchange alone](#eliminating-a-nested-exchange) would change the selected field.

[`Runtime.route`](../../SonatinaExamples/Branch/Runtime.lean) checks that the cut uses the flag occurrence and partitions symbolic offsets with each arm's actual split. It accepts a pair of variables delivered directly or through the exchange consumer. Its result carries [`Runtime.Routes`](../../SonatinaExamples/Branch/Runtime.lean). For every assignment of values to offsets and either tag, reading the selected offset gives the first field of the interpreted command. Specializing to packed calldata gives [`Runtime.readsOperand`](../../SonatinaExamples/Branch/Runtime.lean). No input word is available to the compiler.

### Which certificate reaches the machine?

[`Runtime.Program`](../../SonatinaExamples/Branch/Runtime.lean) is a sequent with an erased proof that routing succeeds. Unsupported shapes ([`RuntimeBranch.unsupported`](../../SonatinaExamples/Checks/Branch.lean)) fail before selection. A routing proof establishes implementability. Admission to the candidate pool additionally requires agreement on the full returned word for every calldata input ([`Runtime.tests`](../../SonatinaExamples/Branch/Runtime.lean)). With operands 7 and 263, exchanging the offsets ([`RuntimeBranch.misrouted`](../../SonatinaExamples/Checks/Branch.lean)) and folding to the first input ([`RuntimeBranch.badFold`](../../SonatinaExamples/Checks/Branch.lean)) both violate this requirement.

[`Runtime.runSelected`](../../SonatinaExamples/Branch/Runtime.lean) quantifies over either layout, any cost function on supported terms and any list of certified alternatives to the initial term. The original heads the pool. For every calldata and storage, [`Runtime.runCandidate`](../../SonatinaExamples/Branch/Runtime.lean) composes source agreement, the actual winner's equivalence and its emission proof. Neither the cost nor the layout depends on runtime inputs.

The two IR terms route to the same offsets. Bytes and gas tie between them ([`RuntimeBranch.originalWins`](../../SonatinaExamples/Checks/Branch.lean)). Charging for an exchange instead selects the second term ([`RuntimeBranch.secondWins`](../../SonatinaExamples/Checks/Branch.lean)). The execution check ([`RuntimeBranch.fusedRun`](../../SonatinaExamples/Checks/Branch.lean)) applies the same theorem to that winner. Separately, the bytes objective chooses a shared suffix and the gas objective chooses duplicated returns ([`RuntimeBranch.prices`](../../SonatinaExamples/Checks/Branch.lean)). When both routes name the same offset, [`Runtime.emit`](../../SonatinaExamples/Branch/Runtime.lean) emits a single unconditional load and return.

[`Runtime.correct`](../../SonatinaExamples/Branch.lean) starts the local opcode machine at PC zero with empty stack, empty memory and zero active words. Word-bounded storage makes this entry well formed ([`BranchCode.entryWellFormed`](../../SonatinaExamples/Branch/Code.lean)), including the 1,024-word stack limit. Both objectives return one word within 16 steps, preserve storage and report the path gas bound. [`Runtime.layout`](../../SonatinaExamples/Branch.lean) bounds the encoded size by 24 bytes. Every jump follows a fitting `PUSH1` whose byte offset resolves to a `JUMPDEST` ([`BranchCode.ValidTargets`](../../SonatinaExamples/Branch/Code.lean)). A target inside a push immediate fails ([`RuntimeBranch.intoImmediate`](../../SonatinaExamples/Checks/Branch.lean)).

The proof starts with a parsed conditional and the model's calldata word function. The [independent byte sweep](../../scripts/check_branch_bytes.py) executes the serialized programs on boundary inputs. Parsing, a general register or stack allocator, byte decoding and EVMLean refinement remain open.

## Conditional return example

For `if word0 then return 263 else return 7`, the source ([`Source.eval`](../../SonatinaExamples/Branch/Source.lean)) observes the selected literal modulo 256. The compiler client ([`Program`](../../SonatinaExamples/Branch/Source.lean)) holds the natural numbers outside the IR. Its command takes a flag of type \(1 \oplus 1\) and returns a reference of that type. The [`tests`](../../SonatinaExamples/Branch/Source.lean) compare the low bytes of the resulting literals for both flag values.

1. [`initial`](../../SonatinaExamples/Branch/Source.lean) constructs a case on the flag ([`branch`](../../SonatinaExamples/Branch/Source.lean)). The zero arm returns a left reference and the nonzero arm returns a right reference. The caller ([`lookup`](../../SonatinaExamples/Branch/Source.lean)) looks up the reference in the literal table. Lean checks routing for arbitrary closed arms ([`Source.routing`](../../SonatinaExamples/Checks/Source.lean)) and full values before observation ([`Source.fullValues`](../../SonatinaExamples/Checks/Source.lean)). With literals 0 and 1, reversing the arms ([`Source.swapped`](../../SonatinaExamples/Checks/Source.lean)) breaks the source contract at zero input.
2. [`decideFold`](../../SonatinaExamples/Branch/Source.lean) asks whether every route through the consumer ([`arms`](../../SonatinaExamples/Branch/Source.lean)) agrees with the zero arm under a supplied observer. It uses [`decideFinite`](#deriving-obligations-from-a-consumer) on the flag. For 7 and 263, the byte observer permits the fold and full lookup rejects it ([`Source.observerMatters`](../../SonatinaExamples/Checks/Source.lean)). For 7 and 42, distinct references prevent folding ([`Source.noFold`](../../SonatinaExamples/Checks/Source.lean)) and two references to the same entry permit it ([`Source.sameReference`](../../SonatinaExamples/Checks/Source.lean)).
3. [`alternatives`](../../SonatinaExamples/Branch/Source.lean) uses this decision on the initial source program with the byte observer. On success, [`fold`](../../SonatinaExamples/Branch/Source.lean) changes `Command .pure [bit] [bit]` to `Command .pure [.one] []`, eliminating the flag input. The closed command ([`direct`](../../SonatinaExamples/Branch/Source.lean)) returns unit and the caller supplies the zero-input literal. The [`Candidate`](../../Sonatina/Core/Choice.lean) carries proof of agreement on the observable byte.
4. [`select`](../../SonatinaExamples/Branch/Source.lean) compares the initial program and any folded candidate under the backend cost ([`BranchCompiler.cost`](../../SonatinaExamples/Branch.lean)). [`emit`](../../SonatinaExamples/Branch.lean) uses the absence of a dynamic input ([`BranchCompiler.constant_sound`](../../SonatinaExamples/Branch.lean)) to establish input independence and emit a straight-line return. Otherwise it evaluates the term at both flags. The backend ([`BranchCompiler.price`](../../SonatinaExamples/Branch.lean)) chooses whether to share or duplicate the return instructions.

[`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean) covers both objectives, arbitrary calldata and storage, and an initially empty stack and memory at PC zero. With fuel 16, the local opcode machine returns one word, preserves storage and reports the stated path gas bound. Byte checks ([`CompiledBranch.foldedBytes`](../../SonatinaExamples/Checks/Branch.lean)) cover all three layouts. The theorem starts with a parsed expression and ends at opcode execution. Parsing, arbitrary runtime operands and execution of encoded bytes by EVMLean remain outside its scope.

[`runCandidate`](../../SonatinaExamples/Branch.lean) composes three facts at the flag supplied by calldata. The input certificate ([`initialCorrect`](../../SonatinaExamples/Branch/Source.lean)) relates the source to the initial program. The rewrite witness ([`Candidate.correct`](../../Sonatina/Core/Choice.lean)) relates that program to the chosen term. The emission theorem ([`BranchCompiler.run`](../../SonatinaExamples/Branch.lean)) relates the chosen term to machine execution. The [constant-return test](../notes/prototype-audit.md#what-does-the-branch-compiler-test) distinguishes an invalid rewrite from a backend error.

## Private writes

Consider two stores to key `i` with runtime inputs `x` and `y`. The first store returns unit to a consumer that discards it. The second returns to an arbitrary consumer `k`.

```text
perform (store i) x (drop (perform (store i) y k))
    ↦ cut x (drop (perform (store i) y k))
```

The pass keeps the first input split and explicitly consumes `x`. The producer is pure. Disposing of its result cannot suppress a heap request. The second store sees the heap returned by the first in the source and the original heap in the replacement.

### What can the continuation distinguish?

Partition the input environment at the first store. Evaluate the producer on its share to get a cell \(v\). Lower the successor on the remaining inputs to a computation \(K\). For a heap \(t\) containing \(i\), the exact obligation for observer \(O\) is

$
O(\mathrm{run}(K,t[i\mapsto v])) = O(\mathrm{run}(K,t)).
$

If the key is absent, the left side observes a trap. [`PrivateWrite.exactNeed`](../../Sonatina/Analysis/PrivateWrite.lean) proves both directions between [`PrivateWrite.Need`](../../Sonatina/Analysis/PrivateWrite.lean) and agreement of the two commands, including that case. The observer can inspect the exit occurrence, payload, ordered publications and every cell of the returned heap. The heap machine returns a unit error on an unowned access, exposing neither a heap nor the publication prefix. A state-bearing halt uses a distinct exit and returns both.

[`PrivateWrite.alternatives`](../../Sonatina/Analysis/PrivateWrite.lean) recognizes this two-store pattern at the root. It checks key equality without executing the producers. For an observer satisfying [`PrivateWrite.Extensional`](../../Sonatina/Analysis/PrivateWrite.lean), agreement at every heap lookup suffices. The second store makes the two heaps agree at every key, or both executions trap on their first access. [`PrivateWrite.overwrite`](../../Sonatina/Analysis/PrivateWrite.lean) propagates that agreement through every later load and store. No comparison of function-valued heaps by native equality is required.

### Which evidence reaches the winner?

Each [`PrivateWrite.Input`](../../Sonatina/Analysis/PrivateWrite.lean) gives the environment and a split into sent heap and caller frame. [`PrivateWrite.Safe`](../../Sonatina/Analysis/PrivateWrite.lean) requires successful execution on the sent heap alone at **every** admitted input. The source supplies that proof. The pass derives it for the replacement by observing whether execution traps. This condition also applies to any additional candidates.

1. [`PrivateWrite.rejoin`](../../Sonatina/Analysis/PrivateWrite.lean) relates the actual run on the sent heap to a whole-heap run with the very same frame. [`PrivateWrite.access`](../../Sonatina/Analysis/PrivateWrite.lean) uses [`Heap.avoids`](../../Sonatina/Resources/HeapMachine.lean) to exclude reads and writes of retained keys throughout that run.
2. [`Candidate.choose`](../../Sonatina/Core/Choice.lean) includes the original and keeps it on a tie. For any cost function and certified pool, [`PrivateWrite.verifySelected`](../../Sonatina/Analysis/PrivateWrite.lean) uses the winner’s equality to transport a receipt indexed by the source observation. It places that receipt at the end of the winner’s own access proof. [`PrivateWrite.runSelected`](../../Sonatina/Analysis/PrivateWrite.lean) recovers exactly the transported receipt at the fixed heap machine.

| Check | Distinguishing fact |
| --- | --- |
| Runtime operands | A write penalty selects the replacement ([`PrivateWrite.eliminates`](../../Sonatina/Checks/PrivateWrite.lean)). For any cost the second operand and retained cell survive ([`PrivateWrite.selected`](../../Sonatina/Checks/PrivateWrite.lean)), as does the caller’s ticket ([`PrivateWrite.recorded`](../../Sonatina/Checks/PrivateWrite.lean)). [`PrivateWrite.constants`](../../Sonatina/Checks/PrivateWrite.lean) covers closed producers. |
| [`PrivateWrite.differentKeys`](../../Sonatina/Checks/PrivateWrite.lean) | Both keys are owned. The pass declines to remove the first store. |
| [`PrivateWrite.readReturned`](../../Sonatina/Checks/PrivateWrite.lean) | The payload contains the value read before the overwrite. |
| [`PrivateWrite.publication`](../../Sonatina/Checks/PrivateWrite.lean) | The log contains that value even after the overwrite. |
| [`PrivateWrite.earlyExit`](../../Sonatina/Checks/PrivateWrite.lean) | A second exit skips the handler containing the overwrite. The heap still contains the first value. |
| [`PrivateWrite.retained`](../../Sonatina/Checks/PrivateWrite.lean) | A discarded read and a write followed by restoration pass the final observation. Both violate the access proof and trap on the sent heap. |

The rule is sufficient for adjacent writes. Finding opportunities through intervening commands, exposing events on failing paths and translating these effects to target instructions remain open.

## Lowering an owned update

A separate client connects a resource-indexed call to the same sequent interpreter. [`OwnedUpdate.update`](../../Sonatina/Analysis/OwnedUpdate.lean) sends a single typed cell and receives the same key back. For a fixed pure producer, [`OwnedUpdate.compile`](../../Sonatina/Analysis/OwnedUpdate.lean) consults a policy on the visible key. Denial emits no program. Equal keys give the same visible action ([`OwnedUpdate.sameCode`](../../Sonatina/Analysis/OwnedUpdate.lean)), independently of the sent value, frame and provider. The executable grant can differ from the admission used to construct the caller’s dependent receipt.

The command ([`OwnedUpdate.body`](../../Sonatina/Analysis/OwnedUpdate.lean)) loads the cell, runs the producer, stores its output and reads it back to return it. Reading back avoids duplicating the producer’s linear result. A mismatched cell returns the mismatch tag without writing. A missing cell traps. On an admitted typed cell, [`OwnedUpdate.execution`](../../Sonatina/Analysis/OwnedUpdate.lean) identifies the exit, log and final heap with the source reply.

[`OwnedUpdate.lower`](../../Sonatina/Analysis/OwnedUpdate.lean) uses [`Retain.keeps`](../../Prelude/Separation/Free.lean) at the source and [`Heap.protects`](../../Sonatina/Resources/HeapMachine.lean) along the actual primitive requests. [`OwnedUpdate.runLower`](../../Sonatina/Analysis/OwnedUpdate.lean) ties the emitted command and grant to that verification and preserves the original reply-dependent receipt. See the [audit cases](../notes/prototype-audit.md#can-a-verified-call-lower-to-heap-operations) for independent failures of access control and output agreement.

## Supporting results on runs and resources

The [dependent rule for a hole](../../ARCHITECTURE.md#dependent-separation-at-the-hole) also needs an account of what a continuation retains across a call.

- For [one returning call](../notes/resource-polynomials.md), the same dependent action used by a pure cut describes a command with a continuation when applied to an interface that carries both resource splits. Applying it again to a contract gives the evidence required by that continuation. [Extending a local adapter](../notes/resource-lenses.md#verify-locally) uses the actual return split in both the term and its proof.
- For [a well-founded sequence of calls](../notes/resource-polynomials.md#sequencing-returning-calls), each reply determines the next resource index. The next admission can depend on the evidence returned by the preceding call. Carrying a separate frame through the sequence requires a [local contract or additional proof](../notes/resource-polynomials.md#what-the-continuation-can-retain).
- [Verified implementation substitution](../notes/resource-lenses.md#substituting-a-verified-implementation) replaces each abstract call by a well-founded computation. The caller’s proof applies at the actual resumption split. The contract must specify any intermediate observations the caller needs to preserve.
- [Deriving the requirement on an implementation](../notes/resource-lenses.md#what-does-a-caller-require-of-a-lowering) is exact for a fixed continuation. When one implementation supplies several calls, the enclosing proof can constrain their replies jointly.
- [`Lift.verify`](../../Sonatina/Checks/Reassociation.lean) transfers partial correctness given a run isomorphism, a map back to source admissions and a map forward on postconditions over corresponding runs. It assumes those maps and does not establish termination.
- [`Rule`](../../Sonatina/Checks/Reassociation.lean) states the obligation for verification under reassociation of three resource fragments. [`Frame.checked`](../../Sonatina/Checks/Reassociation.lean) preserves a particular third heap fragment containing the sum of two values. A rule connecting the effectful execution of a sequent to that resource calculation remains open.
