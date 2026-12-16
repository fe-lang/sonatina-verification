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

- [Every section conforms](../../PreludeTests/ResourceLens.lean#L599), [one exists](../../PreludeTests/ResourceLens.lean#L602), and [every run returns equal bits](../../PreludeTests/ResourceLens.lean#L607).
- [Verification implies a contradiction](../../PreludeTests/ResourceLens.lean#L611). It must handle `false` followed by `true`. No fixed section can produce that path.

[Extracting a continuation obligation](../../Prelude/Separation/Free.lean#L359) and [reassembling it](../../Prelude/Separation/Free.lean#L366) are exact for that proof discipline. The counterexample rules out a converse from success under every conforming section to verification under the original contract. A changing resource index, history or request identity could make the two issues distinct. Any such semantics needs its own argument.

### Permission to issue a call

Consider an interface with one possible request and one possible reply. [`DepPoly.noCall`](../../Prelude/Container/Section.lean#L168) gives the caller no admissions. [Every provider conforms](../../PreludeTests/Container.lean#L360) because it owes a postcondition only when given an admission. [A provider exists](../../PreludeTests/Container.lean#L362). If the caller issues the request anyway, [every execution returns the expected value](../../PreludeTests/Container.lean#L365), and [verification against each provider’s graph succeeds](../../PreludeTests/Container.lean#L367). [The original contract still forbids the call](../../PreludeTests/Container.lean#L371).

This is a control for the proposed fixed-provider criterion. A graph records which reply a provider gives. Replacing the original contract by that graph also replaces its precondition.

### Two admissions for one pure result

[One admission](../../Sonatina/Checks/Consumer.lean#L19) forces the left payload to be zero. The other forces the right payload to be zero. The consumer forgets the tag. [`Requirements`](../../Sonatina/Analysis/Consumer.lean#L82) chooses a single admission before seeing the tag. [Neither works](../../Sonatina/Checks/Consumer.lean#L44).

A pure supplier satisfying the contract supplies **both** postconditions at the same answer. Package the family \((a : P.\mathrm{Pre}(u)) \to P.\mathrm{Post}(u,a,x)\) under one unit admission. [Conversion works both ways](../../Sonatina/Checks/Consumer.lean#L99). The [same checker premise now holds](../../Sonatina/Checks/Consumer.lean#L107), and [every satisfying section and producer yields zero](../../Sonatina/Checks/Consumer.lean#L111). This identifies a limitation of choosing one admission from the given contract. The [exact demand for a particular producer](../architecture/verification.md#what-must-a-replacement-producer-prove) still applies.

### Two different issues

[Ask two distinct commands](../../PreludeTests/ResourceLens.lean#L536) and require equal replies. Both constant implementations work. Any fixed, independent per-issue contract accepting both [accepts their mixture](../../PreludeTests/ResourceLens.lean#L566), which fails. This is the scope of [`noExact`](../../PreludeTests/ResourceLens.lean#L571).

For the pure answer family, choose a single bit for the whole implementation and require both commands to return it. [Extraction](../../PreludeTests/ResourceLens.lean#L581) and [reassembly](../../PreludeTests/ResourceLens.lean#L588) prove that this is exact. One bit of shared information suffices here. The example establishes neither a need to retain complete paths nor an advantage for any particular search strategy.

## Who can touch the frame?

The caller [sends nothing](../../PreludeTests/ResourceLens.lean#L669) and retains an exclusive cell containing `false`. Its postcondition requires the same final cell. An [implementation](../../Prelude/Separation/Free.lean#L199) of the [expanded interface](../../Prelude/Separation/Polynomial.lean#L62) sees the entire issue. It can [send the cell twice](../../PreludeTests/ResourceLens.lean#L646) to a target operation that flips it. The update is enforced by the [reply type](../../PreludeTests/ResourceLens.lean#L631). A [total provider](../../PreludeTests/ResourceLens.lean#L661) [satisfying the contract](../../PreludeTests/ResourceLens.lean#L665) executes the calls.

| Implementation | Cell during target calls | Final cell |
| --- | --- | --- |
| Expanded, with [verified substitution](../../PreludeTests/ResourceLens.lean#L676) | [`false → true → false`](../../PreludeTests/ResourceLens.lean#L690) | [`false`](../../PreludeTests/ResourceLens.lean#L680) |
| Local identity extended with [`Impl.extend`](../../Prelude/Separation/Free.lean#L214) | [No calls](../../PreludeTests/ResourceLens.lean#L701) | [`false`](../../PreludeTests/ResourceLens.lean#L698) |

Final equality suffices for the stated observation. A scheduler promising exclusive access throughout execution needs to exclude the first implementation. The trace records resources sent at call boundaries. A claim about hidden reads or writes inside a primitive also needs a locality guarantee from that primitive.

## What does the branch compiler test?

[`Program s`](../../SonatinaExamples/Branch/Source.lean#L54) contains a typed command, a caller and a source agreement proof for **both** flags. Two arbitrary inhabitants are therefore [equivalent under the byte observer](../../SonatinaExamples/Checks/Branch.lean#L66). [The machine result for any such program](../../SonatinaExamples/Checks/Branch.lean#L70) follows directly from source agreement and the backend theorem, without using the selector’s equivalence witness.

This protects the example against wrong answers. It also means a well-typed wrong candidate cannot enter this client to test the optimizer’s proof obligation. The [candidate generator](../../SonatinaExamples/Branch/Source.lean#L100) offers at most one fold alongside the original. For an unfolded branch, [emission](../../SonatinaExamples/Branch.lean#L44) evaluates both flag cases and selects a template by objective. The example leaves arbitrary runtime data, effectful substitution and the [benefit of retaining source structure](../../ROADMAP.md#3-test-the-sequentialization-hypothesis) open.

## Where does the resource structure matter?

The [indexed demand](../../Prelude/Separation/Free.lean#L359) and [implementation specification](../../Prelude/Separation/Free.lean#L409) can also be extracted by recursion over ordinary `FreeDep`. The checks recover [the first type](../../PreludeTests/ResourceLens.lean#L736) and [the second type](../../PreludeTests/ResourceLens.lean#L741) by reindexing along [`toFreeBind`](../../Prelude/Separation/Free.lean#L84) and [`toFreeSubst`](../../Prelude/Separation/Free.lean#L253). The indices, split witnesses and admissible continuations still constrain which computations can be formed. Inhabiting the same types leaves agreement of the computed witnesses and relative cost to be shown.

[`siteDemand`](../../Sonatina/Checks/Universes.lean#L240) identifies the postconditions by reduction for a supplied site whose result contract already asks for verification of the continuation. Deriving that obligation from a sequent command remains a separate compiler problem.

## Execution limits and controls

- **Selector.** With the default Lean 4.29 interpreter, the source is zero, alternatives are even naturals, the observer is parity and the cost is the number itself. At 1,000 alternatives the winner is zero. At 10,000 the interpreter exits with a deep recursion error in [`Candidate.rank`](../../Sonatina/Core/Choice.lean#L43), which compares after returning from the recursive call. Native limits were not measured.
- **Stack bound.** The [machine description](../../Backend/Evm/EvmMachine.lean#L9) includes oversized stacks among invalid configurations. [`bounded`](../../Backend/Evm/EvmMachine.lean#L238) checks only successors. [`STOP` succeeds with 1,025 entry words](../../Backend/Evm/Checks/EvmMachine.lean#L219) for any calldata and storage. The [symbolic addition test](../../Backend/Evm/Checks/EvmMachine.lean#L207) likewise constrains the output height. [`WellFormed`](../../Backend/Evm/EvmMachine.lean#L552) already expresses the entry bound. The [branch theorem](../../SonatinaExamples/Branch.lean#L85) starts with an empty stack.
- **Proof replay.** The baseline passed the full verification gate, including the axiom audit of 4,593 declarations and independent kernel replay. The linked counterexamples live in check modules and exercise those same library definitions.
- **Byte execution.** For all 65,536 pairs of bytes \(i,j\), the [generator](../../scripts/prototype_audit.lean) uses literals \(i+256,j+2^{256}\), both size and gas objectives, and the [independent byte checker](../../scripts/check_branch_bytes.py) runs each output on calldata words zero and \(2^{256}-1\). All 262,144 executions agreed on the returned word and modeled gas. Lengths matched the expected 8, 20 or 22 bytes and all 195,840 taken jumps landed on instruction boundaries marked `JUMPDEST`. This checks the emitted templates on a bounded input set. Refinement against EVMLean remains open.

## Replay

Run from the repository root with the pinned toolchain. The full gate includes the Lean witnesses. The byte sweep and interpreter stress test are separate. The last command is expected to fail on the audited selector.

```sh
python3 scripts/verify.py
python3 scripts/check_branch_bytes.py
lake env lean --run scripts/prototype_audit.lean rank 1000
lake env lean --run scripts/prototype_audit.lean rank 10000
```
