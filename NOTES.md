# Source contracts (pending inline docstring migration)

Lawrence, Stele, and EVM source-contract reference tables. Architectural design
invariants (`N1`–`N6`) and the four products live in
[ARCHITECTURE.md](ARCHITECTURE.md); bibliography and SHA-256 provenance live in
[docs/citation.md](docs/citation.md).

## Source contracts

### Lawrence's source semantics

Sections 2.6.7 and 2.7 (pp. 43–47) distinguish value edges, dynamically linear
state use, observable results, and sets of admissible execution traces.
Sequentialization narrows the allowed traces and preserves observables. For the
finite pure fragment, §2.7.2 defines observations by the final result markings,
with non-strict gamma selection.

The trace set of §2.7.3 ranges over evaluation strategies and orders, and over
the nets that hash-consing, node cloning, and flattening produce. The number
of evaluations of a stateful node is fixed. Speculation is finite, so it adds
no non-termination (§2.7.2).

A gamma node selects between two tuples of operands, and a tuple can contain
the state (§2.6.2). Its reduction rules are `γ(true, v, ∘) ↦ v` and
`γ(false, ∘, v) ↦ v`, where `∘` needs no marking (§2.7.2). A state edge marks
each operation that has a side effect or that can fail to terminate, and each
other operation can be speculated (§2.2.3). Appendix B.2 translates a gamma
node on the state to a conditional in the state monad. Appendix B.4 forbids
the application of one stateful operation to two different states.

The absence of a state edge does not make an operation total. Appendix B.7
prefers an explicit gamma test before an operation that can raise an
exception, such as a test for a zero divisor. That operation has no state
edge, and the thesis names its speculation as an open issue.

Sections 5.2–5.3 (pp. 99–103) define sharing on an unshared VSDG as explicit
partitions. The presentation in §5.2 is stateless (footnote 3). Reuse and tail
partitions intersect only on identical nodes, and they commute. Shared
transitions require corresponding operand and result sharing. Reuse sharing
follows matching producers. Tail sharing follows matching consumers and
mutually exclusive alternatives. Shared places impose register-coalescing
constraints. Shared gamma nodes introduce the same-dependants rule and a
restriction on speculative writes.

One operation box at a join does not establish these obligations.

The thesis leaves two items informal. Footnote 18 of §2.7.3 leaves the
relation between reduction steps and program operations informal. §5.3 defines
the speculative-write restriction through the produced PDG and leaves an
internal form to future work.

### Fixed-occurrence pure dependencies

Source: §2.2.2 (pp. 28–29). The fragment has unique producers, ordered
operands, and topological orders that respect operand dependencies. It is
finite, acyclic, total, pure, and single-result, and every operation occurrence
executes once. Branches, loops, state edges, sharing partitions, duplication,
and speculation are outside it.

Required checks:

| Graph | Expected realizations |
| --- | --- |
| `A` precedes `B`; `C` independent | Exactly `A B C`, `A C B`, `C A B` |
| Diamond with a join that uses one operand twice | Both dependency-respecting consumer orders; the repeated operand keeps one producer |
| Output selection that discards a computed value | The discarded occurrence still executes once |

### Figure 5.6: reuse followed by tail sharing

Source: p. 100, with definitions on pp. 99–102.

```text
if P then f(g(h(x))) else f(g'(h(x)))
```

The depicted result computes `h(x)` once before the test of `P`, evaluates only
the selected `g` or `g'`, and computes one shared `f` after reconvergence. The
two `h` occurrences have reuse sharing. The two `f` occurrences have tail
sharing. The corresponding argument and result places share registers. The
unshared realization has seven boxes and the shared realization has five,
with the predicate test as an explicit box. A run executes four calls, the
test included.

### Figure 5.7: incompatible sharing opportunities and speculation

Source: §5.3.1, pp. 103–104.

```text
if P1 then (A, X) else if P2 then (B, X) else (A, Y)
```

The paths are `T`, `FT`, and `FF`. The result places of the first component
are coalesced as `r1`, and those of the second as `r2`. Neither register
occurs in the computations `A`, `B`, `X`, `Y`. Each of `A`, `B`, `X`, `Y` counts
as one abstract instruction. All arrangements execute one test on `T` and two
on `FT` and `FF`.

| Native arrangement | Static non-test instructions | Dynamic non-test instructions on `T / FT / FF` | Work outside the selected source leaf |
| --- | --- | --- | --- |
| 5.7(a), CFG sharing `X` | 5: two `A`, one each `B`, `X`, `Y` | 2 / 2 / 2 | None |
| 5.7(a), CFG sharing `A` | 5: two `X`, one each `A`, `B`, `Y` | 2 / 2 / 2 | None |
| 5.7(b), reuse sharing `A`, `X` | 4: one each `A`, `B`, `X`, `Y` | 2 / 3 / 3 | `A` on `FT`; `X` on `FF` |
| 5.7(c), mixture with two moves | 6: one each `A`, `B`, `X`, `Y`, two moves | 3 / 3 / 3 | `A` on `FT`; moves on `T`, `FF` |
| 5.7(c), mixture that shares the move | 6: `A`, `B`, `Y`, two `X`, one move | 3 / 3 / 3 | `A` on `FT`; moves on `T`, `FF` |

In (b), reuse sharing speculates `A` and `X` before the tests. In (c), `A` is
held in an additional register `rA`, and explicit moves copy it into the
coalesced result register. Both mixtures use `rA`.

For a total pure interpretation, the returned pair is `(A, X)`, `(B, X)`, or
`(A, Y)` on the three paths. Speculation of partial or effectful operations
needs its own semantic conditions. A claimed improvement on (a) must preserve
its baseline under the original assumptions and account for each additional
test, retained tag, storage location, and recomputation.

### Loops

Source: §2.6.6, §2.7.2, §2.7.3, §5.4 (pp. 105–106), and §5.5.2. A VSDG has
no cycle. A loop is an infinite graph, written with the `μ` operator
(§2.6.6). Its meaning is the limit of the meanings of the finite approximants
`Gⁿ`. `Gⁿ` is `G` after `n` flattenings of all its complex nodes, with `⊥` at
each place that is still the result of a complex node, and at each place
below a bound on the depth from the root (§2.7.2). The RVSDG is finite. Its `iter` node names a net that contains the
node, and it is a jump to the entrance of that net (§5.5.2).

A loop in the unshared VSDG is an infinite unfolding. Sharing partitions on
that unfolding give the loop choices:

| Choice | Sharing in the unfolding |
| --- | --- |
| Unpeeling | The operations of the first iteration have no tail sharing with the later iterations. `while (P) do C` becomes `if (P) {C; while (P) do C}`. |
| Unrolling | Each body operation is tail-shared with its equivalent at a fixed distance of more than one iteration (Figure 5.9(b)). |
| Software pipelining | Only some operations of the first iterations are tail-shared. Figure 5.9(a) speculates one copy of the repeated operation. |
| Placement of an invariant operation | Copies that are tail-shared across iterations execute in each iteration. Copies that are reuse-shared execute once (Figure 5.10). |

A level of pipelining, with its unpeeling and unrolling, is a pair of
isomorphic cuts across the unfolding. The VSDG specifies no level of
pipelining, because hash-consing is permitted across iterations (§2.7.3).

### Stele and EVM: failure, gas, and loops

Stele is the example frontend, and the EVM is the example backend. Source:
EquiVM at revision `fc74a64` and EVMLean at revision `fd4f5e6`. The paths
below are relative to each package.

| Fact | Location |
| --- | --- |
| Stele arithmetic uses unbounded integers. `add`, `sub`, and `mul` are total. `div`, `mod`, `sdiv`, and `srem` revert for a zero divisor. | EquiVM `Stele/Semantics/ValueOps.lean`, `evalBinaryOp?` |
| A Stele evaluation returns a value, reverts, or stops with an error for an ill-formed program. | EquiVM `Stele/Result.lean`, `EvalResult` |
| EVM `DIV` and `MOD` are total and return zero for a zero divisor. | EVMLean `Ethereum/UInt256.lean`, `div`, `mod` |
| The EVM exceptions are `OutOfFuel`, `InvalidInstruction`, `OutOfGass`, `BadJumpDestination`, `StackOverflow`, `StackUnderflow`, `InvalidMemoryAccess`, and `StaticModeViolation`. The stack limit is 1024 items. `DUP16` needs 16 items and `SWAP16` needs 17. | EVMLean `Ethereum/Exception.lean`, `Ethereum/Semantics.lean` (`Z`), `Ethereum/Instr.lean` |
| EVM execution has a fuel argument. Fuel above the available gas never gives `OutOfFuel`, so gas bounds each execution. | EVMLean `Ethereum/Semantics.lean` (`X`), `Ethereum/Theory/NoOutOfFuel.lean` |
| A Stele `while` has an inductive big-step relation. The executable interpreter has a fuel argument and an oracle, with soundness and completeness theorems against the relation. | EquiVM `Stele/Semantics/Exec.lean` (`ExecStmt`), `Stele/Interp/Sound.lean`, `Stele/Interp/Complete.lean` |
| Stele tracks no gas. `gasleft()` returns any word, and the gas of an external call is existential. | EquiVM `Stele/Semantics/Exec.lean` (`letGas`), `Stele/Semantics/Calls.lean` |
| Refinement relates a successful EVM run to a Stele result with equal final account maps and related return data. An EVM revert refines a Stele revert, and its payload has no constraint. | EquiVM `Stele/Refine.lean`, `execResultsEquiv` |
| When the EVM run has no gas left, refinement holds for each Stele result. The relation does not force termination. | EquiVM `Stele/Refine.lean`, `runtimeRefinementFor.outOfGas` |

Consequences:

- A Stele division is a test for a zero divisor, a revert in one case, and the
  total EVM division in the other case. The EVM division is a total pure
  operation, so it can be before the test. The revert cannot.
- The refinement relation of EquiVM does not preserve gas. For that
  observation, each total pure EVM operation satisfies copy and discard
  naturality, and gas is a cost.
- The direction from source runs to target runs needs a statement that the
  refinement relation does not give: a gas bound above which the run of the
  generated code does not end with out-of-gas.
- The refinement relation does not compare the state after a revert, so an
  effect before a revert has no observation at this boundary. The equation
  sets keep the order of effects.
- The source and the target define loops with an inductive relation and a
  function with fuel. The target has no divergence, because gas bounds each
  execution.
- A stack underflow, a stack overflow, and a bad jump destination are
  obligations of the lowering. The source has no equivalent failure.
