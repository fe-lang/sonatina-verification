# What does a verified rewrite guarantee?

The optimizer needs evidence at three points. The source contract determines which computations count as equivalent. A candidate must be feasible for the target. The execution proof must apply to the artifact that actually wins.

| Question | Distinguishing case |
| --- | --- |
| Does failure of a verification premise imply a wrong result? | [Two admissions](#two-admissions-for-one-pure-result) can describe a single pure answer more precisely together. |
| Does a correct result authorize a request? | [A forbidden call](#permission-to-issue-a-call) can return the expected value under every provider. |
| Does preserving the final frame establish exclusive access? | [A discarded read or a restored write](#who-can-touch-the-frame) can leave the same result and storage. |
| Does a typed program belong in the cost comparison? | [A wrong arm can assemble and an equivalent join can fail to lower](#which-candidates-can-win). |

The [roadmap](../../ROADMAP.md#audit-acceptance-criteria) records the scope of each result. [Replay](#replay) runs the checks and interpreter probes.

## Which executions must a proof cover?

### The same issue twice

A request proof ([`FreeDep.request`](../../Prelude/Container/Verified.lean)) chooses an admission and covers every reply carrying the corresponding postcondition. A path through that proof ([`FreeDep.Runs`](../../Prelude/Container/Verified.lean)) can choose a different permitted reply at each occurrence. Execution ([`FreeDep.run`](../../Prelude/Container/Verified.lean)) uses one total section throughout. A section is a function of the entire issue, including its resource data.

For example, [`GuardedCall.twice`](../../PreludeTests/Container.lean) implements the permitted query by asking the same Boolean question twice. A fixed provider gives the same answer both times ([`GuardedCall.separate`](../../PreludeTests/Container.lean)). A permission proof for the [enclosing caller](#can-a-permission-check-survive-lowering) must account for a path that first chooses `false` and then `true` ([`GuardedCall.noAdmissionTree`](../../PreludeTests/Container.lean)). When the issue includes the current state, two calls at the same address can be different issues.

### Permission to issue a call

Consider an interface with one possible request and one possible reply. [`DepPoly.noCall`](../../Prelude/Container/Section.lean) gives the caller no admissions. Every provider conforms ([`Permission.conforms`](../../PreludeTests/Container.lean)) because it owes a postcondition only when given an admission. A provider exists ([`Permission.witness`](../../PreludeTests/Container.lean)). If the caller issues the request anyway, every execution returns the expected value ([`Permission.everyRunOK`](../../PreludeTests/Container.lean)), and verification against each provider’s graph succeeds ([`Permission.byGraph`](../../PreludeTests/Container.lean)). The original contract still forbids the call ([`Permission.noAdmission`](../../PreludeTests/Container.lean)).

The graph alone characterizes results. Given a total section `p`, [`FixedProvider.ofRun`](../../Prelude/Container/Verified.lean) takes evidence of `Q (x.run p)` to `FreeDep p.graph Q x`. Running it ([`FreeDep.run`](../../Prelude/Container/Verified.lean)) with graph evidence ([`Section.graphEvidence`](../../Prelude/Container/Section.lean)) returns the supplied witness ([`FixedProvider.runOfRun`](../../Prelude/Container/Verified.lean)). This says nothing about whether the original precondition holds.

### Two admissions for one pure result

One admission ([`Admissions.offered`](../../Sonatina/Checks/Consumer.lean)) forces the left payload to be zero. The other forces the right payload to be zero. The consumer forgets the tag. [`Consumer.Requirements`](../../Sonatina/Analysis/Consumer.lean) chooses a single admission before seeing the tag. Neither works ([`Admissions.noShared`](../../Sonatina/Checks/Consumer.lean)).

A pure supplier satisfying the contract supplies **both** postconditions at the same answer. Package the family \((a : P.\mathrm{Pre}(u)) \to P.\mathrm{Post}(u,a,x)\) under one unit admission. This preserves supplier evidence in both directions ([`Admissions.regroup`](../../Sonatina/Checks/Consumer.lean)). The derived rule ([`Admissions.verifyTogether`](../../Sonatina/Checks/Consumer.lean)) uses the cut and its cover. The checker premise holds ([`Admissions.sharedBoth`](../../Sonatina/Checks/Consumer.lean)), and every satisfying section ([`Admissions.forEverySection`](../../Sonatina/Checks/Consumer.lean)) and producer ([`Admissions.forEveryProducer`](../../Sonatina/Checks/Consumer.lean)) yields zero. Removing the guarantee for the right tag admits a producer that returns one ([`Admissions.missingRight`](../../Sonatina/Checks/Consumer.lean)).

The isomorphism concerns evidence at a **total, pure answer**. If the original admission type is empty, the family of postconditions is vacuous. Giving it a unit admission would authorize a forbidden request ([`Admissions.admitsForbidden`](../../Sonatina/Checks/Consumer.lean)) if used to check calls. The [exact demand for a particular producer](../architecture/verification.md#what-must-a-replacement-producer-prove) still applies.

### Two different issues

**Proposed test for a pass that selects one implementation at two sites.** Call a pure function on `false` and on `true` and require equal replies. The two constant functions satisfy this requirement. Identity and negation fail. Independent per-input tests accepting both constants also admit the two failing mixtures. A joint test could choose one bit for the implementation and require both replies to equal it. The [acceptance criterion](../../ROADMAP.md#from-proofs-to-compiler-operations) is to derive such a test from the caller and compare it against all four functions.

## Can a permission check survive lowering?

Consider two tests for an implementation. Check permissions on the entire tree of replies allowed by the target contract. Separately, check the required result for every fixed provider. Both tests can pass on each operation and the permission check can still fail after substitution.

The source and target both permit only the query tagged `false`. The source promises the answer `false`. The target permits either answer and has a conforming provider ([`GuardedCall.inhabited`](../../PreludeTests/Container.lean)). The verified caller ([`GuardedCall.verified`](../../PreludeTests/Container.lean)) makes the forbidden query only if the answer is `true`. Either way the caller returns `false`.

Implement the source query ([`GuardedCall.twice`](../../PreludeTests/Container.lean)) by asking the same target question twice and taking the exclusive OR of the answers. Each call has permission. With one fixed provider, the answers agree and their exclusive OR is `false`. The implementation passes both tests ([`GuardedCall.separate`](../../PreludeTests/Container.lean)). Yet a permission proof for the substituted tree implies a contradiction ([`GuardedCall.noAdmissionTree`](../../PreludeTests/Container.lean)). It must admit the forbidden call after the replies `false` and `true`.

### Keep the admission and fix the reply

The checked construction ([`FixedProvider.along`](../../Prelude/Container/Verified.lean)) uses the existing `DepPoly` and `FreeDep`. For a contract \(S\) and a total section \(p\) with evidence of \(S\), specialize the contract at each request \(a\).

$$
S_p.\mathrm{Pre}(a) = S.\mathrm{Pre}(a)
\qquad
S_p.\mathrm{Post}(a,h,d) = (p(a) = d).
$$

The request rule still requires \(h\). Only the reply \(p(a)\) can continue. Conformance ([`FixedProvider.specialize`](../../Prelude/Container/Verified.lean)) supplies the original postcondition at exactly that admission and reply. Specializing an existing proof preserves its result witness ([`FixedProvider.runSpecialize`](../../Prelude/Container/Verified.lean)). Given permission along this path, [`FixedProvider.withResult`](../../Prelude/Container/Verified.lean) installs a dependent result proof and execution recovers it ([`FixedProvider.runWithResult`](../../Prelude/Container/Verified.lean)).

For each conforming target provider \(p\), check the implementation ([`FixedProvider.implements`](../../Prelude/Container/Verified.lean)) against the specialized target contract \(T_p\). Its induced source provider ([`FixedProvider.induced`](../../Prelude/Container/Verified.lean)) answers each query by running that implementation against \(p\). Substitution ([`FixedProvider.lower`](../../Prelude/Container/Verified.lean)) uses that same provider throughout the caller. Two lowerings compose ([`FixedProvider.compose`](../../Prelude/Container/Verified.lean)), and the computed dependent witness agrees ([`FixedProvider.runLower`](../../Prelude/Container/Verified.lean)) after transport along the equality of results.

| When the caller makes the forbidden query | Result under every fixed provider | Permission under the specialized contract |
| --- | --- | --- |
| The two replies differ | `false` | Verified after substitution ([`GuardedCall.linked`](../../PreludeTests/Container.lean)) |
| The two replies agree | `false` ([`GuardedCall.sameResult`](../../PreludeTests/Container.lean)) | Impossible for every provider ([`GuardedCall.rejected`](../../PreludeTests/Container.lean)) |

The unconditional forbidden call ([`Permission.stillForbidden`](../../PreludeTests/Container.lean)) also fails. The distinction survives even when the caller’s return value hides the violation.

### Can the caller choose an admission before linking?

The quantifier order matters. For every conforming provider we can construct a proof, and that construction can inspect the entire provider. In one example ([`AdmissionChoice.anticipates`](../../PreludeTests/Container.lean)), either Boolean is a valid admission. The proof uses the **second** reply as its admission for the **first** request. Two conforming providers agree on the first reply ([`AdmissionChoice.dependsOnLater`](../../PreludeTests/Container.lean)) yet the proof chooses different first admissions. A caller that has seen only the same history in both runs cannot make those choices.

A constant choice also works ([`AdmissionChoice.uniform`](../../PreludeTests/Container.lean)) for this computation. The example distinguishes properties of a supplied proof from the existence of a different proof suitable for separate compilation. A compiler needs to establish which choices it must actually make before linking and which evidence serves only to justify a result.

### When is the choice independent of the provider?

Suppose each request \(a\) has a decision procedure \(d(a) : \mathrm{Dec}(S.\mathrm{Pre}(a))\) fixed independently of the provider. In the specialized contract \(S_p\), the reply still has to equal \(p(a)\) whichever admission we choose. This lets us change the admission with a specification map ([`AdmissionChoice.useDecision`](../../PreludeTests/Container.lean)). In the original contract the postcondition can depend on the admission, so this argument would need an additional map of postconditions.

At a reached request, the existing proof rules out a negative decision. The positive decision supplies the new admission ([`AdmissionChoice.atRequest`](../../PreludeTests/Container.lean)), and the continuation uses the same procedure. Identical requests receive identical admissions ([`AdmissionChoice.sameChoice`](../../PreludeTests/Container.lean)) even across different providers. Execution recovers the original dependent result witness ([`AdmissionChoice.runDecision`](../../PreludeTests/Container.lean)). The guarded example works with this policy after lowering ([`GuardedCall.decided`](../../PreludeTests/Container.lean)) and denies the forbidden query ([`GuardedCall.forbiddenRejected`](../../PreludeTests/Container.lean)).

The executable choice comes from \(d\). The proof that justifies it can still depend on \(p\). The constant policy ([`AdmissionChoice.beforeLink`](../../PreludeTests/Container.lean)) replaces the admission that predicted the second reply. The old admission can differ ([`AdmissionChoice.changed`](../../PreludeTests/Container.lean)). Code that inspects the old witness therefore needs a separate comparison.

**Visible inputs matter.** A decision can be independent of the provider and still inspect information hidden from the caller. If the emitted action or refusal factors through the available inputs, equal visible inputs give equal actions ([`AdmissionChoice.sameVisible`](../../PreludeTests/Container.lean)). Choosing a hidden tag fails this test ([`AdmissionChoice.noVisiblePolicy`](../../PreludeTests/Container.lean)). Ignoring the tag passes ([`AdmissionChoice.ignoreTag`](../../PreludeTests/Container.lean)). For a choice made before linking, only information available then belongs in that view. A runtime choice may also use replies already received.

These checks assume a supplied decision procedure and a total, conforming provider for a well-founded computation. They do not synthesize a decision procedure for arbitrary contracts or grant repeated stateful calls the same reply.

## Who can touch the frame?

A caller retains slot 2 containing 19. Compare the storage update with variants that read and discard this slot, or write zero and restore 19 before performing the update. All three agree on the returned word and every final cell on the whole heap ([`Storage.sameWholeResults`](../../SonatinaExamples/Checks/Storage.lean)). The two variants fail both the sent-heap safety requirement and the request-by-request proof ([`Storage.rejectFrameAccess`](../../SonatinaExamples/Checks/Storage.lean)).

### At each request

[`Storage.selectedProof`](../../SonatinaExamples/Storage.lean) checks the winner’s requests against [`Heap.outside`](../../Sonatina/Resources/HeapMachine.lean). Loads and stores trap on an unowned key. Successful execution on the sent heap and an initial split give evidence that each request on the whole heap avoids the caller’s frame ([`Heap.avoids`](../../Sonatina/Resources/HeapMachine.lean)).

Two reads that discard their answers agree on the whole heap ([`HiddenRead.indistinguishable`](../../Sonatina/Checks/StateSeparation.lean)). The permitted read succeeds on its own cell ([`HiddenRead.allowed`](../../Sonatina/Checks/StateSeparation.lean)). The hidden read traps on that fragment ([`HiddenRead.denied`](../../Sonatina/Checks/StateSeparation.lean)) and violates the protected boundary ([`HiddenRead.cannotPeek`](../../Sonatina/Checks/StateSeparation.lean)). It still satisfies the locality relation ([`HiddenRead.stillLocal`](../../Sonatina/Checks/StateSeparation.lean)), which allows that error on the smaller heap. This is why successful execution on the sent heap is a premise.

### Inside a primitive

The access check also applies to the emitted instructions. On the sample input the two variants both return 37 with slot 2 still holding 19 ([`Storage.hiddenRead`](../../SonatinaExamples/Checks/Storage.lean), [`Storage.hiddenWrite`](../../SonatinaExamples/Checks/Storage.lean)). Both violate machine confinement ([`Storage.forbiddenAtMachine`](../../SonatinaExamples/Checks/Storage.lean)). For eligible artifacts, [the lowering proof](../architecture/verification.md#how-do-access-permissions-compose) checks the actual stack operand at every storage instruction. Given an admission and storage refining the initial whole heap, [`Storage.selectedAccess`](../../SonatinaExamples/Storage.lean) applies to every execution prefix of the winner. It restricts the permitted slots without fixing the order of accesses within that set.

## Which candidates can win?

The [sharing](../../SonatinaExamples/Sharing.lean) and [storage](../../SonatinaExamples/Storage.lean) clients require both a source certificate and successful lowering and assembly before ranking.

| Candidate | What succeeds | Why it cannot win |
| --- | --- | --- |
| Duplicate the addition arm of the sharing example | Assembly succeeds ([`Sharing.wrongArmAssembles`](../../SonatinaExamples/Checks/Sharing.lean)). | Input zero with the right tag refutes agreement ([`Sharing.wrongArmRejected`](../../SonatinaExamples/Checks/Sharing.lean)). |
| Add a join whose handler is never reached | [`Sharing.unused`](../../SonatinaExamples/Checks/Sharing.lean) carries a source certificate. | [`Sharing.unusedErased`](../../SonatinaExamples/Checks/Sharing.lean) emits exactly the baseline code. A reachable unsupported operation still [fails admission](../../SonatinaExamples/Checks/Lower.lean). |
| Pad one arm beyond the jump width | The certified storage candidate lowers. | PUSH1 cannot encode the destination ([`Storage.widthRejected`](../../SonatinaExamples/Checks/Storage.lean)). PUSH2 suffices ([`Storage.widthWidened`](../../SonatinaExamples/Checks/Storage.lean)). |

Storage deletion also requires an admission. On a test heap with 13 at slot zero, a read aliasing the first store makes unguarded deletion return 13 instead of 1 ([`Storage.aliasDiverges`](../../SonatinaExamples/Checks/Storage.lean)). If the last store misses the first address, both runs can return 37 while disagreeing at slot zero ([`Storage.overwriteDiverges`](../../SonatinaExamples/Checks/Storage.lean)). The host guard [`Storage.compileFor`](../../SonatinaExamples/Storage.lean) rejects both inputs ([`Storage.rejectAlias`](../../SonatinaExamples/Checks/Storage.lean)). Ownership remains a separate premise of [`Storage.runSelected`](../../SonatinaExamples/Storage.lean).

[`Sharing.runSelected`](../../SonatinaExamples/Sharing.lean) covers all rankings of the supplied alternatives. [`Storage.runSelected`](../../SonatinaExamples/Storage.lean) covers arbitrary certified pools and rankings. The [benefit of retaining source structure](../../ROADMAP.md#3-test-the-sequentialization-hypothesis) remains open.

## Execution limits and controls

- **Selector.** The interpreter test ([`rank`](../../scripts/prototype_audit.lean)) ranks even naturals against source zero under the parity observer. The selector ([`Candidate.choose`](../../Sonatina/Core/Choice.lean)) uses two tail-recursive traversals. It reverses the prefix ([`Candidate.collect`](../../Sonatina/Core/Choice.lean)) into a linear amount of temporary storage, then prepends earlier candidates ([`Candidate.rank`](../../Sonatina/Core/Choice.lean)) to a suffix with a known minimum. An equal cost favors the earlier position. For 1,000 and 10,000 alternatives the default Lean 4.29 interpreter returns zero under increasing costs and 1,998 and 19,998 respectively under decreasing costs. The probe reads the winning term. It does not traverse the position witness or measure native limits.
- **Stack bound.** The step rule ([`Machine.step`](../../Backend/Evm/EvmMachine.lean)) checks entry height before dispatch. Every run from an oversized stack fails ([`Machine.run_oversized_entry`](../../Backend/Evm/EvmMachine.lean)), including an immediate halt and a stack-reducing instruction ([`run_stop_oversized_entry`](../../Backend/Evm/Checks/EvmMachine.lean)). Successor checking ([`Machine.bounded`](../../Backend/Evm/EvmMachine.lean)) rejects growth beyond 1,024. The symbolic addition test ([`check_symbolic_add_step`](../../Backend/Evm/Checks/EvmMachine.lean)) requires room for both inputs. The raw opcode evaluator assumes its caller enforces the entry bound. Both [`Sharing.runSelected`](../../SonatinaExamples/Sharing.lean) and [`Storage.runSelected`](../../SonatinaExamples/Storage.lean) start with an empty stack.
- **Compiler stack.** The [deep lowering probes](../../ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) test long sequences of cuts and deeply nested producers under the default Lean interpreter stack. They check layout and encoding, including the final instruction offset.
- **Byte execution.** The [independent checker](../../scripts/check_evm_bytes.py) runs four sharing layouts on 1,024 words and four flags each (16,384 executions), then two storage layouts on 4,096 admitted inputs each (8,192 executions). It checks the return word, peak stack, modeled gas, ordered storage accesses and final storage. The exact access sequences describe these examples. The general confinement proof permits other sequences. Refinement of encoded bytes against EVMLean remains open.

## Replay

Run from the repository root with the pinned toolchain. The full gate includes the Lean witnesses. The byte sweeps and interpreter stress tests run separately.

```sh
python3 scripts/verify.py
python3 scripts/check_evm_bytes.py
lake env lean -DwarningAsError=true --run scripts/prototype_audit.lean rank 1000
lake env lean -DwarningAsError=true --run scripts/prototype_audit.lean rank 10000
lake env lean -DwarningAsError=true --run scripts/prototype_audit.lean lower 9000
lake env lean -DwarningAsError=true --run scripts/prototype_audit.lean lower 15000
```
