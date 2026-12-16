# What does a verified rewrite guarantee?

**Adversarial audit of `3bcb5ae`.** The pure cut and substitution theorems hold within their stated assumptions. The audit found no false theorem or incorrect branch output. The main risk is using a proof to justify a decision beyond its scope.

| Decision | What the evidence permits | What remains undecided |
| --- | --- | --- |
| Reject a rewrite | Refute a particular verification premise | Can any admitted execution distinguish the replacement? |
| Issue a call | Predict the answer under a total provider | Does the original contract grant permission to call? |
| Move work past a retained resource | Recover the required frame on return | Could the work access that resource in the meantime? |
| Trust a selected program | Compile a program already certified against the source | Can the optimizer transfer the input certificate to a new term? |

The [roadmap](../../ROADMAP.md#audit-acceptance-criteria) gives the tests for resolving these questions. [Replay the audit](#replay) to reproduce the baseline.

## Which executions must a proof cover?

### The same issue twice

A request proof ([`FreeDep.request`](../../Prelude/Container/Verified.lean)) chooses an admission and covers every reply carrying the corresponding postcondition. A path through that proof ([`FreeDep.Runs`](../../Prelude/Container/Verified.lean)) can choose a different permitted reply at each occurrence. Execution ([`FreeDep.run`](../../Prelude/Container/Verified.lean)) uses one total section throughout. A section is a function of the entire issue, including its resource data.

Ask for the same bit twice ([`Correlation.askTwice`](../../PreludeTests/ResourceLens.lean)) with trivial resources and a contract permitting either reply. Require the two answers to agree.

- Every section conforms ([`Correlation.providerOk`](../../PreludeTests/ResourceLens.lean)), one exists ([`Correlation.witness`](../../PreludeTests/ResourceLens.lean)), both requests have permission ([`Correlation.admitted`](../../PreludeTests/ResourceLens.lean)) and every run returns equal bits ([`Correlation.everyRunOK`](../../PreludeTests/ResourceLens.lean)). Changing the second command allows a conforming provider to distinguish the issues ([`Correlation.distinguishes`](../../PreludeTests/ResourceLens.lean)).
- Verification implies a contradiction ([`Correlation.noVerification`](../../PreludeTests/ResourceLens.lean)). It must handle `false` followed by `true`. No fixed section can produce that path.

Extracting a continuation obligation ([`Free.Verified.toDemand`](../../Prelude/Separation/Free.lean)) and reassembling it ([`Free.Verified.ofDemand`](../../Prelude/Separation/Free.lean)) are exact for that proof discipline. The counterexample rules out a converse from success under every conforming section to verification under the original contract. A changing resource index, history or request identity could make the two issues distinct. Any such semantics needs its own argument.

### Permission to issue a call

Consider an interface with one possible request and one possible reply. [`DepPoly.noCall`](../../Prelude/Container/Section.lean) gives the caller no admissions. Every provider conforms ([`Permission.conforms`](../../PreludeTests/Container.lean)) because it owes a postcondition only when given an admission. A provider exists ([`Permission.witness`](../../PreludeTests/Container.lean)). If the caller issues the request anyway, every execution returns the expected value ([`Permission.everyRunOK`](../../PreludeTests/Container.lean)), and verification against each provider’s graph succeeds ([`Permission.byGraph`](../../PreludeTests/Container.lean)). The original contract still forbids the call ([`Permission.noAdmission`](../../PreludeTests/Container.lean)).

The graph alone characterizes results. Given a total section `p`, [`FixedProvider.ofRun`](../../Prelude/Container/Verified.lean) takes evidence of `Q (x.run p)` to `FreeDep p.graph Q x`. Running it ([`FreeDep.run`](../../Prelude/Container/Verified.lean)) with graph evidence ([`Section.graphEvidence`](../../Prelude/Container/Section.lean)) returns the supplied witness ([`FixedProvider.runOfRun`](../../Prelude/Container/Verified.lean)). This says nothing about whether the original precondition holds.

### Two admissions for one pure result

One admission ([`Admissions.offered`](../../Sonatina/Checks/Consumer.lean)) forces the left payload to be zero. The other forces the right payload to be zero. The consumer forgets the tag. [`Consumer.Requirements`](../../Sonatina/Analysis/Consumer.lean) chooses a single admission before seeing the tag. Neither works ([`Admissions.noShared`](../../Sonatina/Checks/Consumer.lean)).

A pure supplier satisfying the contract supplies **both** postconditions at the same answer. Package the family \((a : P.\mathrm{Pre}(u)) \to P.\mathrm{Post}(u,a,x)\) under one unit admission. This preserves supplier evidence in both directions ([`Admissions.regroup`](../../Sonatina/Checks/Consumer.lean)). The derived rule ([`Admissions.verifyTogether`](../../Sonatina/Checks/Consumer.lean)) uses the existing cut and its split. The checker premise holds ([`Admissions.sharedBoth`](../../Sonatina/Checks/Consumer.lean)), and every satisfying section ([`Admissions.forEverySection`](../../Sonatina/Checks/Consumer.lean)) and producer ([`Admissions.forEveryProducer`](../../Sonatina/Checks/Consumer.lean)) yields zero. Removing the guarantee for the right tag admits a producer that returns one ([`Admissions.missingRight`](../../Sonatina/Checks/Consumer.lean)).

The isomorphism concerns evidence at a **total, pure answer**. If the original admission type is empty, the family of postconditions is vacuous. Giving it a unit admission would authorize a forbidden request ([`Admissions.admitsForbidden`](../../Sonatina/Checks/Consumer.lean)) if used to check calls. The [exact demand for a particular producer](../architecture/verification.md#what-must-a-replacement-producer-prove) still applies.

### Two different issues

Ask two distinct commands ([`Correlation.caller`](../../PreludeTests/ResourceLens.lean)) and require equal replies. Both constant implementations work. Any fixed, independent per-issue contract accepting both accepts their mixture ([`Correlation.mix`](../../PreludeTests/ResourceLens.lean)), which fails. This is the scope of [`Correlation.noExact`](../../PreludeTests/ResourceLens.lean).

For the pure answer family, choose a single bit for the whole implementation and require both commands to return it. Extraction ([`Correlation.extractShared`](../../PreludeTests/ResourceLens.lean)) and reassembly ([`Correlation.plugShared`](../../PreludeTests/ResourceLens.lean)) prove that this is exact. One bit of shared information suffices here. The example establishes neither a need to retain complete paths nor an advantage for any particular search strategy.

## Can a permission check survive lowering?

Consider two tests for an implementation. Check permissions on the entire tree of replies allowed by the target contract. Separately, check the required result for every fixed provider. Both tests can pass on each operation and the permission check can still fail after substitution.

The source and target ([`GuardedCall.allowed`](../../PreludeTests/Container.lean)) both permit only the query tagged `false`. The source promises the answer `false`. The target permits either answer and has a conforming provider ([`GuardedCall.inhabited`](../../PreludeTests/Container.lean)). The verified caller ([`GuardedCall.verified`](../../PreludeTests/Container.lean)) makes the forbidden query only if the answer is `true`. Either way the caller returns `false`.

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

**Visible inputs matter.** The complete resource issue ([`Poly.Issue`](../../Prelude/Separation/Polynomial.lean)) includes the retained frame and split. A decision using either can depend on hidden data. If the emitted action or refusal factors through the available inputs, equal visible inputs give equal actions ([`AdmissionChoice.sameVisible`](../../PreludeTests/Container.lean)). Choosing a hidden tag fails this test ([`AdmissionChoice.noVisiblePolicy`](../../PreludeTests/Container.lean)). Ignoring the tag passes ([`AdmissionChoice.ignoreTag`](../../PreludeTests/Container.lean)). For a choice made before linking, only information available then belongs in that view. A runtime choice may also use replies already received.

These checks assume a supplied decision procedure and a total, conforming provider for a well-founded computation. They do not synthesize a decision procedure for arbitrary contracts or grant repeated stateful calls the same reply.

## Who can touch the frame?

The caller sends nothing ([`FrameAccess.caller`](../../PreludeTests/ResourceLens.lean)) and retains an exclusive cell containing `false`. Its postcondition requires the same final cell. An implementation ([`Poly.Impl`](../../Prelude/Separation/Free.lean)) of the expanded interface ([`Poly.expanded`](../../Prelude/Separation/Polynomial.lean)) sees the entire issue. It can send the cell twice ([`FrameAccess.restore`](../../PreludeTests/ResourceLens.lean)) to a target operation that flips it. The update is enforced by the reply type ([`FrameAccess.op`](../../PreludeTests/ResourceLens.lean)). A total provider ([`FrameAccess.provider`](../../PreludeTests/ResourceLens.lean)) satisfying the contract ([`FrameAccess.providerOk`](../../PreludeTests/ResourceLens.lean)) executes the calls.

| Implementation | Cell during target calls | Final cell |
| --- | --- | --- |
| Expanded, with verified substitution ([`FrameAccess.accepted`](../../PreludeTests/ResourceLens.lean)) | `false → true → false` ([`FrameAccess.intermediateState`](../../PreludeTests/ResourceLens.lean)) | `false` ([`FrameAccess.finalState`](../../PreludeTests/ResourceLens.lean)) |
| Local identity extended with [`Impl.extend`](../../Prelude/Separation/Free.lean) | No calls ([`FrameAccess.noAccess`](../../PreludeTests/ResourceLens.lean)) | `false` ([`FrameAccess.localFinalState`](../../PreludeTests/ResourceLens.lean)) |

Final equality suffices for the stated observation. To promise exclusive access throughout execution the compiler needs two more facts. Each request must keep the protected resource on the caller’s side of the split. Each primitive must respect that boundary.

### At each request

For a protected resource \(F\), strengthen the admission ([`Retain.keeps`](../../Prelude/Separation/Free.lean)) of the existing dependent specification. Write \(s\) for the issue at total resource \(t\).

$$
\mathrm{Pre}_{F}(t,s) =
  \mathrm{Pre}(t,s) \times
  \sum_{r}\mathrm{Sep}(r,F,s.\mathrm{frame}).
$$

The postcondition uses the original admission. Reassociation proves separation at issue ([`Retain.apart`](../../Prelude/Separation/Free.lean)) and recovery of the same resource at every reply ([`Retain.resume`](../../Prelude/Separation/Free.lean)). Internal bind ([`Retain.under`](../../Prelude/Separation/Free.lean)) carries the witness through the requests. Extending a local implementation ([`Retain.extend`](../../Prelude/Separation/Free.lean)) protects its caller’s whole frame. Restriction to a subpart ([`Retain.part`](../../Prelude/Separation/Free.lean)) gives a verified lowering ([`Retain.lower`](../../Prelude/Separation/Free.lean)) that the existing substitution rule accepts.

The check admits the identity ([`FrameAccess.retainsIdentity`](../../PreludeTests/ResourceLens.lean)) and two increments ([`Reuse.retains`](../../PreludeTests/ResourceLens.lean)) with a nonempty frame. Lowering the two increments ([`Reuse.lowerRetains`](../../PreludeTests/ResourceLens.lean)) keeps both receipts in order ([`Reuse.retainedReceipts`](../../PreludeTests/ResourceLens.lean)). It excludes the temporary flip ([`FrameAccess.noToggle`](../../PreludeTests/ResourceLens.lean)) and a read ([`FrameAccess.rejectRead`](../../PreludeTests/ResourceLens.lean)) that discards the value and returns the cell unchanged ([`FrameAccess.peekFinal`](../../PreludeTests/ResourceLens.lean)).

An entry split or a result condition still has to establish ownership for a computation with no requests. Separation implies exclusion only for resources whose algebra enforces it, such as the exclusive cells here.

### Inside a primitive

Even a structurally protected request ([`ReplyLocality.retained`](../../PreludeTests/ResourceLens.lean)) that sends nothing can reveal the retained word ([`ReplyLocality.reveals`](../../PreludeTests/ResourceLens.lean)). Its provider meets a permissive contract ([`ReplyLocality.accepted`](../../PreludeTests/ResourceLens.lean)). Requiring the returned resource and value to depend only on what was sent ([`ReplyLocality.LocalReply`](../../PreludeTests/ResourceLens.lean)) excludes that provider ([`ReplyLocality.notLocal`](../../PreludeTests/ResourceLens.lean)) and admits the increment provider ([`ReplyLocality.increments`](../../PreludeTests/ResourceLens.lean)). This check covers neither the return split nor reads whose results are discarded.

The heap model ([`Heap.machine`](../../Sonatina/Resources/HeapMachine.lean)) gives a stronger test. Run the same primitive body on the sent heap alone. Unowned loads and stores trap. If that execution succeeds, every load and store on the whole heap avoids the retained keys ([`Heap.avoids`](../../Sonatina/Resources/HeapMachine.lean)), including any protected part of the frame ([`Heap.protects`](../../Sonatina/Resources/HeapMachine.lean)). The proof applies machine locality ([`Heap.machineLocal`](../../Sonatina/Resources/HeapMachine.lean)) at each successful step.

Two reads that discard their answers agree on the whole heap ([`HiddenRead.indistinguishable`](../../Sonatina/Checks/StateSeparation.lean)). The permitted read succeeds ([`HiddenRead.onlyOwn`](../../Sonatina/Checks/StateSeparation.lean)) on its own cell. The hidden read traps on that fragment ([`HiddenRead.denied`](../../Sonatina/Checks/StateSeparation.lean)) and violates the protected boundary ([`HiddenRead.cannotPeek`](../../Sonatina/Checks/StateSeparation.lean)). It still satisfies the locality relation ([`HiddenRead.stillLocal`](../../Sonatina/Checks/StateSeparation.lean)), which allows that error on the smaller heap. This is why successful execution on the sent heap is a premise.

### Can a verified call lower to heap operations?

Consider one update ([`HeapUpdate.update`](../../Sonatina/Checks/HeapUpdate.lean)) of an owned cell \(i \mapsto x\). The caller retains a frame \(F\). For a fixed pure function \(f\), the contract ([`HeapUpdate.contract`](../../Sonatina/Checks/HeapUpdate.lean)) requires the reply \(y = f(x)\). The reply carries \(i \mapsto y\) and a split joining that cell with the same \(F\). The source provider ([`HeapUpdate.provider`](../../Sonatina/Checks/HeapUpdate.lean)) constructs this split from the issue split.

The emitted body ([`HeapUpdate.body`](../../Sonatina/Checks/HeapUpdate.lean)) loads \(i\), applies \(f\) to the reply, stores the result at \(i\) and returns it. Equal keys give identical code ([`HeapUpdate.sameCode`](../../Sonatina/Checks/HeapUpdate.lean)) for fixed \(f\). The increment check ([`HeapUpdate.vary`](../../Sonatina/Checks/HeapUpdate.lean)) emits code for cells \((n,b)\) and runs it on \((m,c)\). It returns \(m+1\) and leaves \(c\) alone. The first load determines what gets stored. If the key is absent, the load traps ([`HeapUpdate.missing`](../../Sonatina/Checks/HeapUpdate.lean)) before the store.

Lowering ([`HeapUpdate.lower`](../../Sonatina/Checks/HeapUpdate.lean)) uses the verified call's admission to identify the protected part of \(F\). Success on the sent cell supplies the access proof. Execution on the whole heap ([`HeapUpdate.execution`](../../Sonatina/Checks/HeapUpdate.lean)) returns the value and final heap specified by the source reply. The proof retains the split and recovers exactly the source witness ([`HeapUpdate.runLower`](../../Sonatina/Checks/HeapUpdate.lean)), including a caller-supplied record of the answer ([`HeapUpdate.recorded`](../../Sonatina/Checks/HeapUpdate.lean)).

| Body | Access to protected keys | Returned value and final heap |
| --- | --- | --- |
| Update ([`HeapUpdate.lower`](../../Sonatina/Checks/HeapUpdate.lean)) | None | Both agree |
| Read and discard the retained cell first ([`HeapUpdate.hiddenRead`](../../Sonatina/Checks/HeapUpdate.lean)) | Forbidden read, traps on the sent fragment | Both agree on the whole heap |
| Skip the store ([`HeapUpdate.droppedStore`](../../Sonatina/Checks/HeapUpdate.lean)) | None | Correct value, stale cell |

This check covers one call on the heap machine. It assumes \(f\) is fixed before the issue. It leaves open how to lower a continuation that uses the reply to choose another operation, how to account for failure after a write and how to connect the result to the sequent language and target instructions.

## What does the branch compiler test?

The typed program ([`Program`](../../SonatinaExamples/Branch/Source.lean)) carries an input convention, a command and a caller. The source agreement proof ([`initialCorrect`](../../SonatinaExamples/Branch/Source.lean)) is specific to the initial program. Lowering a candidate ([`runCandidate`](../../SonatinaExamples/Branch.lean)) requires the rewrite witness to carry that agreement to the replacement. The pipeline theorem ([`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean)) applies this rule to the selected candidate.

The closed program returning 7 ([`returnLiteral`](../../SonatinaExamples/Branch/Source.lean)) is well typed for both comparisons. Under the low-byte observer it agrees with the branch on 7 and 263 ([`Source.acceptsSeven`](../../SonatinaExamples/Checks/Source.lean)). For 7 and 42, the nonzero input refutes agreement ([`Source.rejectsSeven`](../../SonatinaExamples/Checks/Source.lean)). The machine correctly executes the constant ([`CompiledBranch.wrongOnNonzero`](../../SonatinaExamples/Checks/Branch.lean)) and returns 7 where the source requires 42. The optimizer must exclude that replacement.

Changing only the rewrite witness ([`CompiledBranch.certificateIndependent`](../../SonatinaExamples/Checks/Branch.lean)) preserves the price and emitted bytes. The candidate generator ([`alternatives`](../../SonatinaExamples/Branch/Source.lean)) offers at most one fold. Emission ([`BranchCompiler.emit`](../../SonatinaExamples/Branch.lean)) evaluates both flag cases for an unfolded branch. Arbitrary runtime operands, effectful substitution and the [benefit of retaining source structure](../../ROADMAP.md#3-test-the-sequentialization-hypothesis) remain open.

## Where does the resource structure matter?

Indexed trees ([`Poly.Free`](../../Prelude/Separation/Free.lean)) constrain which calls can be formed. A reply chooses a subtree at the resource index determined by its split. An ordinary tree can return a different index without issuing a call. The indexed representation rules that out ([`Reuse.noJump`](../../PreludeTests/ResourceLens.lean)).

Once the tree exists, ordinary dependent verification ([`Free.Verified`](../../Prelude/Separation/Free.lean)) suffices. The comparisons for bind ([`Free.toFreeBind`](../../Prelude/Separation/Free.lean)) and substitution ([`Free.toFreeSubst`](../../Prelude/Separation/Free.lean)) relate every branch to the ordinary computation. Extraction uses the comparisons backwards and reassembly uses them forwards. The bind ([`Free.Verified.recoverBind`](../../Prelude/Separation/Free.lean)) and substitution ([`Free.Verified.recoverSubst`](../../Prelude/Separation/Free.lean)) laws identify the resulting witness with the original at each conforming total provider. They make no claim of equality between whole proof trees. A split-sensitive test ([`Tagged.recoverFlip`](../../PreludeTests/ResourceLens.lean)) flips the issue and reply tags and retains the provider’s receipt.

**Cost of reindexing.** The comparison ([`Free.bindAgreement`](../../Prelude/Separation/Free.lean)) takes the continuation’s comparison as an argument, so it can resume directly when an implementation returns. Moving evidence along the comparison still costs time. The table gives median milliseconds for five paired runs of the Lean 4.29 interpreter on Apple silicon, alternating which version ran first.

| Operation | Source depth | Indexed recursion at `3168d14` | Shared verification |
| --- | ---: | ---: | ---: |
| Bind | 8 | 36.90 | 64.45 |
| Bind | 64 | 32.24 | 54.70 |
| Bind | 512 | 31.45 | 53.89 |
| Substitution | 8 | 138.36 | 217.86 |
| Substitution | 64 | 136.43 | 216.76 |
| Substitution | 512 | 135.80 | 216.02 |

Each row covers 8,192 source requests divided into chains of the stated depth. Each chain starts with false and sends the negation of each echoed reply ([`Correlation.echo`](../../PreludeTests/ResourceLens.lean)) next. Bind adds one final request per chain. Substitution implements each request with a single call. Timings include building the proof, extracting the obligation, reassembling it, running it and checking a numeric receipt. All 23,360 receipts agreed across the ten runs. The measurements concern this interpreter workload only.

[`siteDemand`](../../Sonatina/Checks/Universes.lean) identifies the postconditions by reduction for a supplied site whose result contract already asks for verification of the continuation. Deriving that obligation from a sequent command remains a separate compiler problem.

## Execution limits and controls

- **Selector.** The interpreter test ([`rank`](../../scripts/prototype_audit.lean)) ranks even naturals against source zero under the parity observer. The audited revision exhausts the default interpreter stack at 10,000 alternatives. The selector ([`Candidate.choose`](../../Sonatina/Core/Choice.lean)) uses two tail-recursive traversals. It reverses the prefix ([`Candidate.collect`](../../Sonatina/Core/Choice.lean)) into a linear amount of temporary storage, then prepends earlier candidates ([`Candidate.rank`](../../Sonatina/Core/Choice.lean)) to a suffix with a known minimum. An equal cost favors the earlier position. For 1,000 and 10,000 alternatives the default Lean 4.29 interpreter returns zero under increasing costs and 1,998 and 19,998 respectively under decreasing costs. The probe reads the winning term. It does not traverse the position witness or measure native limits.
- **Stack bound.** The step rule ([`Machine.step`](../../Backend/Evm/EvmMachine.lean)) checks entry height before dispatch. Every run from an oversized stack fails ([`Machine.run_oversized_entry`](../../Backend/Evm/EvmMachine.lean)), including an immediate halt and a stack-reducing instruction ([`run_stop_oversized_entry`](../../Backend/Evm/Checks/EvmMachine.lean)). Successor checking ([`Machine.bounded`](../../Backend/Evm/EvmMachine.lean)) rejects growth beyond 1,024. The symbolic addition test ([`check_symbolic_add_step`](../../Backend/Evm/Checks/EvmMachine.lean)) requires room for both inputs. The raw opcode evaluator assumes its caller enforces the entry bound. The branch theorem ([`BranchCompiler.correct`](../../SonatinaExamples/Branch.lean)) starts with an empty stack.
- **Proof replay.** The baseline passed the full verification gate, including the axiom audit of 4,593 declarations and independent kernel replay. The linked counterexamples live in check modules and exercise those same library definitions.
- **Byte execution.** For all 65,536 pairs of bytes \(i,j\), the [generator](../../scripts/prototype_audit.lean) uses literals \(i+256,j+2^{256}\), both size and gas objectives, and the [independent byte checker](../../scripts/check_branch_bytes.py) runs each output on calldata words zero and \(2^{256}-1\). All 262,144 executions agreed on the returned word and modeled gas. Lengths matched the expected 8, 20 or 22 bytes and all 195,840 taken jumps landed on instruction boundaries marked `JUMPDEST`. This checks the emitted templates on a bounded input set. Refinement against EVMLean remains open.

## Replay

Run from the repository root with the pinned toolchain. The full gate includes the Lean witnesses. The byte sweep and interpreter stress tests run separately from the full gate. [CI](../../.github/workflows/lean_action_ci.yml) also runs both selector tests.

```sh
python3 scripts/verify.py
python3 scripts/check_branch_bytes.py
lake env lean --run scripts/prototype_audit.lean rank 1000
lake env lean --run scripts/prototype_audit.lean rank 10000
```
