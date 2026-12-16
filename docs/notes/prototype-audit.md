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

A [request proof](../../Prelude/Container/Verified.lean#L38) chooses an admission and covers every reply carrying the corresponding postcondition. A [path through that proof](../../Prelude/Container/Verified.lean#L156) can choose a different permitted reply at each occurrence. [Execution](../../Prelude/Container/Verified.lean#L83) uses one total section throughout. A section is a function of the entire issue, including its resource data.

[Ask for the same bit twice](../../PreludeTests/ResourceLens.lean#L592) with trivial resources and a contract permitting either reply. Require the two answers to agree.

- [Every section conforms](../../PreludeTests/ResourceLens.lean#L599), [one exists](../../PreludeTests/ResourceLens.lean#L602), [both requests have permission](../../PreludeTests/ResourceLens.lean#L750) and [every run returns equal bits](../../PreludeTests/ResourceLens.lean#L607). Changing the second command allows [a conforming provider to distinguish the issues](../../PreludeTests/ResourceLens.lean#L757).
- [Verification implies a contradiction](../../PreludeTests/ResourceLens.lean#L611). It must handle `false` followed by `true`. No fixed section can produce that path.

[Extracting a continuation obligation](../../Prelude/Separation/Free.lean#L359) and [reassembling it](../../Prelude/Separation/Free.lean#L366) are exact for that proof discipline. The counterexample rules out a converse from success under every conforming section to verification under the original contract. A changing resource index, history or request identity could make the two issues distinct. Any such semantics needs its own argument.

### Permission to issue a call

Consider an interface with one possible request and one possible reply. [`DepPoly.noCall`](../../Prelude/Container/Section.lean#L168) gives the caller no admissions. [Every provider conforms](../../PreludeTests/Container.lean#L360) because it owes a postcondition only when given an admission. [A provider exists](../../PreludeTests/Container.lean#L362). If the caller issues the request anyway, [every execution returns the expected value](../../PreludeTests/Container.lean#L365), and [verification against each provider’s graph succeeds](../../PreludeTests/Container.lean#L367). [The original contract still forbids the call](../../PreludeTests/Container.lean#L371).

The graph alone characterizes results. Given a total section `p`, [`ofRun`](../../PreludeTests/Container.lean#L423) takes evidence of `Q (x.run p)` to `FreeDep p.graph Q x`. [Running it](../../Prelude/Container/Verified.lean#L83) with [graph evidence](../../Prelude/Container/Section.lean#L157) [returns the supplied witness](../../PreludeTests/Container.lean#L426). This says nothing about whether the original precondition holds.

### Two admissions for one pure result

[One admission](../../Sonatina/Checks/Consumer.lean#L19) forces the left payload to be zero. The other forces the right payload to be zero. The consumer forgets the tag. [`Requirements`](../../Sonatina/Analysis/Consumer.lean#L82) chooses a single admission before seeing the tag. [Neither works](../../Sonatina/Checks/Consumer.lean#L44).

A pure supplier satisfying the contract supplies **both** postconditions at the same answer. Package the family \((a : P.\mathrm{Pre}(u)) \to P.\mathrm{Post}(u,a,x)\) under one unit admission. This [preserves supplier evidence in both directions](../../Sonatina/Checks/Consumer.lean#L101). The [derived rule](../../Sonatina/Checks/Consumer.lean#L109) uses the existing cut and its split. The [checker premise holds](../../Sonatina/Checks/Consumer.lean#L118), and [every satisfying section](../../Sonatina/Checks/Consumer.lean#L122) and [producer](../../Sonatina/Checks/Consumer.lean#L128) yields zero. Removing the guarantee for the right tag admits [a producer that returns one](../../Sonatina/Checks/Consumer.lean#L139).

The isomorphism concerns evidence at a **total, pure answer**. If the original admission type is empty, the family of postconditions is vacuous. Giving it a unit admission [would authorize a forbidden request](../../Sonatina/Checks/Consumer.lean#L147) if used to check calls. The [exact demand for a particular producer](../architecture/verification.md#what-must-a-replacement-producer-prove) still applies.

### Two different issues

[Ask two distinct commands](../../PreludeTests/ResourceLens.lean#L536) and require equal replies. Both constant implementations work. Any fixed, independent per-issue contract accepting both [accepts their mixture](../../PreludeTests/ResourceLens.lean#L566), which fails. This is the scope of [`noExact`](../../PreludeTests/ResourceLens.lean#L571).

For the pure answer family, choose a single bit for the whole implementation and require both commands to return it. [Extraction](../../PreludeTests/ResourceLens.lean#L581) and [reassembly](../../PreludeTests/ResourceLens.lean#L588) prove that this is exact. One bit of shared information suffices here. The example establishes neither a need to retain complete paths nor an advantage for any particular search strategy.

## Can a permission check survive lowering?

Consider two tests for an implementation. Check permissions on the entire tree of replies allowed by the target contract. Separately, check the required result for every fixed provider. Both tests can pass on each operation and the permission check can still fail after substitution.

The [source and target](../../PreludeTests/Container.lean#L483) both permit only the query tagged `false`. The source promises the answer `false`. The target permits either answer and [has a conforming provider](../../PreludeTests/Container.lean#L489). The [verified caller](../../PreludeTests/Container.lean#L496) makes the forbidden query only if the answer is `true`. Either way the caller returns `false`.

[Implement the source query](../../PreludeTests/Container.lean#L503) by asking the same target question twice and taking the exclusive OR of the answers. Each call has permission. With one fixed provider, the answers agree and their exclusive OR is `false`. The implementation [passes both tests](../../PreludeTests/Container.lean#L508). Yet a [permission proof for the substituted tree implies a contradiction](../../PreludeTests/Container.lean#L517). It must admit the forbidden call after the replies `false` and `true`.

### Keep the admission and fix the reply

The [checked construction](../../PreludeTests/Container.lean#L386) uses the existing `DepPoly` and `FreeDep`. For a contract \(S\) and a total section \(p\) with evidence of \(S\), specialize the contract at each request \(a\).

$$
S_p.\mathrm{Pre}(a) = S.\mathrm{Pre}(a)
\qquad
S_p.\mathrm{Post}(a,h,d) = (p(a) = d).
$$

The request rule still requires \(h\). Only the reply \(p(a)\) can continue. [Conformance](../../PreludeTests/Container.lean#L393) supplies the original postcondition at exactly that admission and reply. [Specializing an existing proof preserves its result witness](../../PreludeTests/Container.lean#L403). Given permission along this path, [`withResult`](../../PreludeTests/Container.lean#L408) installs a dependent result proof and [execution recovers it](../../PreludeTests/Container.lean#L416).

For each conforming target provider \(p\), [check the implementation](../../PreludeTests/Container.lean#L431) against the specialized target contract \(T_p\). Its [induced source provider](../../PreludeTests/Container.lean#L437) answers each query by running that implementation against \(p\). [Substitution](../../PreludeTests/Container.lean#L445) uses that same provider throughout the caller. [Two lowerings compose](../../PreludeTests/Container.lean#L450), and [the computed dependent witness agrees](../../PreludeTests/Container.lean#L464) after transport along the equality of results.

| When the caller makes the forbidden query | Result under every fixed provider | Permission under the specialized contract |
| --- | --- | --- |
| The two replies differ | `false` | [Verified after substitution](../../PreludeTests/Container.lean#L526) |
| The two replies agree | [`false`](../../PreludeTests/Container.lean#L531) | [Impossible for every provider](../../PreludeTests/Container.lean#L537) |

The [unconditional forbidden call](../../PreludeTests/Container.lean#L548) also fails. The distinction survives even when the caller’s return value hides the violation.

### Can the caller choose an admission before linking?

The quantifier order matters. For every conforming provider we can construct a proof, and that construction can inspect the entire provider. In [one example](../../PreludeTests/Container.lean#L561), either Boolean is a valid admission. The proof uses the **second** reply as its admission for the **first** request. [Two conforming providers agree on the first reply](../../PreludeTests/Container.lean#L569) yet the proof chooses different first admissions. A caller that has seen only the same history in both runs cannot make those choices.

[A constant choice also works](../../PreludeTests/Container.lean#L575) for this computation. The example distinguishes properties of a supplied proof from the existence of a different proof suitable for separate compilation. A compiler needs to establish which choices it must actually make before linking and which evidence serves only to justify a result.

### When is the choice independent of the provider?

Suppose each request \(a\) has a decision procedure \(d(a) : \mathrm{Dec}(S.\mathrm{Pre}(a))\) fixed independently of the provider. In the specialized contract \(S_p\), the reply still has to equal \(p(a)\) whichever admission we choose. This lets us [change the admission with a specification map](../../PreludeTests/Container.lean#L593). In the original contract the postcondition can depend on the admission, so this argument would need an additional map of postconditions.

At a reached request, the existing proof rules out a negative decision. [The positive decision supplies the new admission](../../PreludeTests/Container.lean#L598), and the continuation uses the same procedure. [Identical requests receive identical admissions](../../PreludeTests/Container.lean#L608) even across different providers. [Execution recovers the original dependent result witness](../../PreludeTests/Container.lean#L619). The guarded example [works with this policy after lowering](../../PreludeTests/Container.lean#L690) and [denies the forbidden query](../../PreludeTests/Container.lean#L694).

The executable choice comes from \(d\). The proof that justifies it can still depend on \(p\). The [constant policy](../../PreludeTests/Container.lean#L653) replaces the admission that predicted the second reply. [The old admission can differ](../../PreludeTests/Container.lean#L658). Code that inspects the old witness therefore needs a separate comparison.

**Visible inputs matter.** The complete [resource issue](../../Prelude/Separation/Polynomial.lean#L48) includes the retained frame and split. A decision using either can depend on hidden data. If the emitted action or refusal factors through the available inputs, [equal visible inputs give equal actions](../../PreludeTests/Container.lean#L634). [Choosing a hidden tag fails this test](../../PreludeTests/Container.lean#L662). [Ignoring the tag passes](../../PreludeTests/Container.lean#L669). For a choice made before linking, only information available then belongs in that view. A runtime choice may also use replies already received.

These checks assume a supplied decision procedure and a total, conforming provider for a well-founded computation. They do not synthesize a decision procedure for arbitrary contracts or grant repeated stateful calls the same reply.

## Who can touch the frame?

The caller [sends nothing](../../PreludeTests/ResourceLens.lean#L669) and retains an exclusive cell containing `false`. Its postcondition requires the same final cell. An [implementation](../../Prelude/Separation/Free.lean#L199) of the [expanded interface](../../Prelude/Separation/Polynomial.lean#L62) sees the entire issue. It can [send the cell twice](../../PreludeTests/ResourceLens.lean#L646) to a target operation that flips it. The update is enforced by the [reply type](../../PreludeTests/ResourceLens.lean#L631). A [total provider](../../PreludeTests/ResourceLens.lean#L661) [satisfying the contract](../../PreludeTests/ResourceLens.lean#L665) executes the calls.

| Implementation | Cell during target calls | Final cell |
| --- | --- | --- |
| Expanded, with [verified substitution](../../PreludeTests/ResourceLens.lean#L676) | [`false → true → false`](../../PreludeTests/ResourceLens.lean#L690) | [`false`](../../PreludeTests/ResourceLens.lean#L680) |
| Local identity extended with [`Impl.extend`](../../Prelude/Separation/Free.lean#L214) | [No calls](../../PreludeTests/ResourceLens.lean#L701) | [`false`](../../PreludeTests/ResourceLens.lean#L698) |

Final equality suffices for the stated observation. To promise exclusive access throughout execution the compiler needs two more facts. Each request must keep the protected resource on the caller’s side of the split. Each primitive must respect that boundary.

### At each request

For a protected resource \(F\), [strengthen the admission](../../PreludeTests/ResourceLens.lean#L772) of the existing dependent specification. Write \(s\) for the issue at total resource \(t\).

$$
\mathrm{Pre}_{F}(t,s) =
  \mathrm{Pre}(t,s) \times
  \sum_{r}\mathrm{Sep}(r,F,s.\mathrm{frame}).
$$

The postcondition uses the original admission. Reassociation proves [separation at issue](../../PreludeTests/ResourceLens.lean#L779) and [recovery of the same resource at every reply](../../PreludeTests/ResourceLens.lean#L784). [Internal bind](../../PreludeTests/ResourceLens.lean#L790) carries the witness through the requests. [Extending a local implementation](../../PreludeTests/ResourceLens.lean#L807) protects its caller’s whole frame. [Restriction to a subpart](../../PreludeTests/ResourceLens.lean#L830) gives a [verified lowering](../../PreludeTests/ResourceLens.lean#L837) that the existing substitution rule accepts.

The check admits [the identity](../../PreludeTests/ResourceLens.lean#L876) and [two increments](../../PreludeTests/ResourceLens.lean#L849) with a nonempty frame. [Lowering the two increments](../../PreludeTests/ResourceLens.lean#L862) keeps [both receipts in order](../../PreludeTests/ResourceLens.lean#L868). It excludes [the temporary flip](../../PreludeTests/ResourceLens.lean#L881) and [a read](../../PreludeTests/ResourceLens.lean#L912) that discards the value and [returns the cell unchanged](../../PreludeTests/ResourceLens.lean#L909).

An entry split or a result condition still has to establish ownership for a computation with no requests. Separation implies exclusion only for resources whose algebra enforces it, such as the exclusive cells here.

### Inside a primitive

Even a [structurally protected request](../../PreludeTests/ResourceLens.lean#L948) that sends nothing can [reveal the retained word](../../PreludeTests/ResourceLens.lean#L953). Its provider [meets a permissive contract](../../PreludeTests/ResourceLens.lean#L941). Requiring the returned resource and value to [depend only on what was sent](../../PreludeTests/ResourceLens.lean#L924) excludes [that provider](../../PreludeTests/ResourceLens.lean#L955) and [admits the increment provider](../../PreludeTests/ResourceLens.lean#L931). This check covers neither the return split nor reads whose results are discarded.

The [heap model](../../Sonatina/Resources/HeapMachine.lean#L75) gives a stronger test. Run the same primitive body on the sent heap alone. Unowned loads and stores trap. If that execution succeeds, [every load and store on the whole heap avoids the retained keys](../../Sonatina/Checks/StateSeparation.lean#L363), including [any protected part of the frame](../../Sonatina/Checks/StateSeparation.lean#L383). The proof applies [machine locality](../../Sonatina/Resources/HeapMachine.lean#L103) at each successful step.

Two reads that discard their answers [agree on the whole heap](../../Sonatina/Checks/StateSeparation.lean#L405). The [permitted read succeeds](../../Sonatina/Checks/StateSeparation.lean#L421) on its own cell. The [hidden read traps on that fragment](../../Sonatina/Checks/StateSeparation.lean#L412) and [violates the protected boundary](../../Sonatina/Checks/StateSeparation.lean#L425). It still [satisfies the locality relation](../../Sonatina/Checks/StateSeparation.lean#L415), which allows that error on the smaller heap. This is why successful execution on the sent heap is a premise.

### Can a verified call lower to heap operations?

Consider [one update](../../Sonatina/Checks/HeapUpdate.lean#L29) of an owned cell \(i \mapsto x\). The caller retains a frame \(F\). For a fixed pure function \(f\), the [contract](../../Sonatina/Checks/HeapUpdate.lean#L33) requires the reply \(y = f(x)\). The reply carries \(i \mapsto y\) and a split joining that cell with the same \(F\). The [source provider](../../Sonatina/Checks/HeapUpdate.lean#L48) constructs this split from the issue split.

The [emitted body](../../Sonatina/Checks/HeapUpdate.lean#L23) loads \(i\), applies \(f\) to the reply, stores the result at \(i\) and returns it. [Equal keys give identical code](../../Sonatina/Checks/HeapUpdate.lean#L40) for fixed \(f\). The [increment check](../../Sonatina/Checks/HeapUpdate.lean#L101) emits code for cells \((n,b)\) and runs it on \((m,c)\). It returns \(m+1\) and leaves \(c\) alone. The first load determines what gets stored. If the key is absent, [the load traps](../../Sonatina/Checks/HeapUpdate.lean#L66) before the store.

[Lowering](../../Sonatina/Checks/HeapUpdate.lean#L85) uses the verified call's admission to identify the protected part of \(F\). Success on the sent cell supplies the access proof. [Execution on the whole heap](../../Sonatina/Checks/HeapUpdate.lean#L69) returns the value and final heap specified by the source reply. The proof retains the split and [recovers exactly the source witness](../../Sonatina/Checks/HeapUpdate.lean#L90), including [a caller-supplied record of the answer](../../Sonatina/Checks/HeapUpdate.lean#L119).

| Body | Access to protected keys | Returned value and final heap |
| --- | --- | --- |
| [Update](../../Sonatina/Checks/HeapUpdate.lean#L85) | None | Both agree |
| [Read and discard the retained cell first](../../Sonatina/Checks/HeapUpdate.lean#L130) | Forbidden read, traps on the sent fragment | Both agree on the whole heap |
| [Skip the store](../../Sonatina/Checks/HeapUpdate.lean#L142) | None | Correct value, stale cell |

This check covers one call on the heap machine. It assumes \(f\) is fixed before the issue. It leaves open how to lower a continuation that uses the reply to choose another operation, how to account for failure after a write and how to connect the result to the sequent language and target instructions.

## What does the branch compiler test?

The [typed program](../../SonatinaExamples/Branch/Source.lean#L54) carries an input convention, a command and a caller. The [source agreement proof](../../SonatinaExamples/Branch/Source.lean#L70) is specific to the initial program. [Lowering a candidate](../../SonatinaExamples/Branch.lean#L84) requires the rewrite witness to carry that agreement to the replacement. The [pipeline theorem](../../SonatinaExamples/Branch.lean#L94) applies this rule to the selected candidate.

The [closed program returning 7](../../SonatinaExamples/Branch/Source.lean#L63) is well typed for both comparisons. Under the low-byte observer it [agrees with the branch on 7 and 263](../../SonatinaExamples/Checks/Source.lean#L50). For 7 and 42, [the nonzero input refutes agreement](../../SonatinaExamples/Checks/Source.lean#L53). The [machine correctly executes the constant](../../SonatinaExamples/Checks/Branch.lean#L67) and returns 7 where the source requires 42. The optimizer must exclude that replacement.

[Changing only the rewrite witness](../../SonatinaExamples/Checks/Branch.lean#L74) preserves the price and emitted bytes. The [candidate generator](../../SonatinaExamples/Branch/Source.lean#L94) offers at most one fold. [Emission](../../SonatinaExamples/Branch.lean#L42) evaluates both flag cases for an unfolded branch. Arbitrary runtime operands, effectful substitution and the [benefit of retaining source structure](../../ROADMAP.md#3-test-the-sequentialization-hypothesis) remain open.

## Where does the resource structure matter?

The [indexed demand](../../Prelude/Separation/Free.lean#L359) and [implementation specification](../../Prelude/Separation/Free.lean#L409) can also be extracted by recursion over ordinary `FreeDep`. The checks recover [the first type](../../PreludeTests/ResourceLens.lean#L736) and [the second type](../../PreludeTests/ResourceLens.lean#L741) by reindexing along [`toFreeBind`](../../Prelude/Separation/Free.lean#L84) and [`toFreeSubst`](../../Prelude/Separation/Free.lean#L253). The indices, split witnesses and admissible continuations still constrain which computations can be formed. Inhabiting the same types leaves agreement of the computed witnesses and relative cost to be shown.

[`siteDemand`](../../Sonatina/Checks/Universes.lean#L240) identifies the postconditions by reduction for a supplied site whose result contract already asks for verification of the continuation. Deriving that obligation from a sequent command remains a separate compiler problem.

## Execution limits and controls

- **Selector.** The [interpreter test](../../scripts/prototype_audit.lean#L17) ranks even naturals against source zero under the parity observer. The audited revision exhausts the default interpreter stack at 10,000 alternatives. The [selector](../../Sonatina/Core/Choice.lean#L81) uses two tail-recursive traversals. It [reverses the prefix](../../Sonatina/Core/Choice.lean#L68) into a linear amount of temporary storage, then [prepends earlier candidates](../../Sonatina/Core/Choice.lean#L46) to a suffix with a known minimum. An equal cost favors the earlier position. For 1,000 and 10,000 alternatives the default Lean 4.29 interpreter returns zero under increasing costs and 1,998 and 19,998 respectively under decreasing costs. The probe reads the winning term. It does not traverse the position witness or measure native limits.
- **Stack bound.** The [step rule](../../Backend/Evm/EvmMachine.lean#L245) checks entry height before dispatch. [Every run from an oversized stack fails](../../Backend/Evm/EvmMachine.lean#L304), including [an immediate halt and a stack-reducing instruction](../../Backend/Evm/Checks/EvmMachine.lean#L220). [Successor checking](../../Backend/Evm/EvmMachine.lean#L238) rejects growth beyond 1,024. The [symbolic addition test](../../Backend/Evm/Checks/EvmMachine.lean#L207) requires room for both inputs. The raw opcode evaluator assumes its caller enforces the entry bound. The [branch theorem](../../SonatinaExamples/Branch.lean#L94) starts with an empty stack.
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
