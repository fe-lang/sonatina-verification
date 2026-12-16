# Sonatina v2

Sonatina is a **verified optimizing compiler under development in Lean 4**. Our goal is production infrastructure that language and backend authors can share. The first application is compiling smart contracts to the Ethereum Virtual Machine (EVM).

The prototype compiles arithmetic, branches and [storage requests](docs/architecture/verification.md#from-storage-requests-to-evm-execution) to typed EVM fragments. It can remove an overwritten store and verify the selected program’s return value, storage update and access permissions. It can compare four ways to share arithmetic across two branches and prove that the selected opcode program returns the source result in a local machine model. A separate [conditional compiler](SonatinaExamples/Branch.lean) accepts a small source language on the command line.

[Design brief](CHARTER.md#core-design-brief) · [Architecture](ARCHITECTURE.md) · [Sequent language](docs/architecture/sequents.md) · [Roadmap](ROADMAP.md) · [Run the example](#run-the-proof-of-concept)

## Why pursue a successor to the VSDG?

A programmer may already have found a good way to short-circuit a test or share work between branches. A Value State Dependence Graph (VSDG) exposes alternatives by leaving execution order open. As [Alan Lawrence points out](docs/vsdg-sequentialization.md#where-the-source-can-help), recovering the programmer’s original choice can then require an expensive search.

**Can we keep a good implementation available while searching for a better one?**

1. The **frontend** translates the source into an [IR term](ARCHITECTURE.md#from-an-ir-term-to-a-verified-implementation) and establishes how it implements the source program.
2. The **optimizer** proposes rewrites. Each [`Candidate`](Sonatina/Core/Choice.lean) carries a proof that the replacement preserves the [specified observations](ARCHITECTURE.md#contextual-equivalence).
3. The **backend** determines which candidates it can compile. The [sharing compiler](SonatinaExamples/Sharing.lean) retains each successful assembly and ranks those programs by target costs.

The selector ([`Candidate.choose`](Sonatina/Core/Choice.lean)) proves that its choice minimizes cost among the original and the supplied alternatives. Whether retaining the frontend’s choices about order and sharing helps us find better code within a fixed search budget is [an open empirical question](ROADMAP.md#3-test-the-sequentialization-hypothesis).

## One language for constructing and changing programs

Sonatina’s intermediate language is an **intrinsically typed sequent calculus expressed in dependent separation logic**. Its formation rules ([`Producer`](Sonatina/Sequent.lean), [`Consumer`](Sonatina/Sequent.lean), [`Command`](Sonatina/Sequent.lean)) follow a pattern inspired by [Schuster et al.](docs/architecture/sequents.md#sources). A producer offers a value. A consumer says what to do with it. A cut connects them to form a command.

```text
Ctx B      = List (Ty B)
Producer L : Ty L.Base → Pred (Ctx L.Base)
Consumer L : Ty L.Base → Ctx L.Base → Pred (Ctx L.Base)
Command L  : Ctx L.Base → Pred (Ctx L.Base)

cut : (Producer L A ∗ Consumer L A Δ) Γ → Command L Δ Γ
```

The [signature](docs/architecture/sequents.md#judgments-and-rules) L names base types and separates pure operations from effectful ones. A [`Model`](Sonatina/Sequent.lean) gives these symbols meaning. The same term can run under different interpretations ([`LargeSharing.interpret`](Sonatina/Checks/Universes.lean)). Following [Rouvoet](docs/architecture/sequents.md#judgments-and-rules), each judgment is a predicate over a list Γ of input types. A producer is pure. A consumer or command can also name alternative exits Δ. For example, `var : Producer L A [A]` reads one input and `covar i : Consumer L A Δ []` forwards its argument to exit `i`.

At a cut, the separating conjunction `∗` routes each input to the producer, the consumer or both. In a [case](docs/architecture/sequents.md#when-do-two-subterms-use-the-same-inputs), each arm records exactly which inputs it needs. Only the selected arm runs. The interpreter ([`Command.eval`](Sonatina/Sequent.lean)) and substitution algorithm ([`Command.subst`](Sonatina/Sequent.lean)) use those same assignments. A `join` binds a local exit to a handler. The other exits bypass it.

The [heap signature](Sonatina/Sequent/Heap.lean) supports loads and stores at runtime addresses and publication of values. A [`Cover.both`](Sonatina/Binding.lean) supplies a computed value to both children from a single occurrence. The [private-write pass](docs/architecture/verification.md#private-writes) removes an overwritten store and preserves the caller’s frame at every access. This path runs on a heap model. The EVM example below uses the pure fragment.

For example, let x and y name two inputs of the same type. Changing only the cover at the pair ([`Exchange.send`](Sonatina/Checks/Sequent.lean)) changes the pair returned at κ.

```text
⟨(x, y) | κ⟩         ⟨(y, x) | κ⟩
```

Both commands are well typed. Whether the optimizer may exchange the fields depends on what the caller observes at κ.

| Continuation and admitted inputs | May the optimizer swap the fields? |
| --- | --- |
| Add the field labels, any inputs | Yes, addition is symmetric ([`swapped`](Sonatina/Checks/Hole.lean)) |
| Return the first field, any inputs | No, the two tags distinguish the orders ([`firstDistinguishes`](Sonatina/Checks/Hole.lean)) |
| Any continuation, inputs known equal | Yes, both orders give the same pair ([`equalInputs`](Sonatina/Checks/Hole.lean)) |

[Aberlé’s dependent polynomial specifications](docs/architecture/sequents.md#execution-and-verification) let a postcondition depend on the evidence that admitted the input. The refill rule ([`Command.refill`](Sonatina/Sequent.lean)) transfers verification between two pure commands if they give the same answer in every admitted environment. Other fillings of the same context may have effects.

The compiler [derives proof obligations from the consumer](docs/architecture/verification.md#deriving-obligations-from-a-consumer). The [exchange pass](docs/architecture/verification.md#eliminating-a-nested-exchange) follows nested right arms and checks symmetry only on pairs that can reach the exchange. It retains the original command alongside a certified alternative for cost comparison. Generalizing the search to other binders and interpreting the rules as [wiring diagrams](ARCHITECTURE.md#open-diagrams-and-their-interpretation) in Kondyrev and Spivak’s \(\mathrm{Int}(\mathrm{Poly}_\star)\) remain open.

## Run the proof of concept

From the repository root with [Lean 4.29.0](lean-toolchain), run `lake build`.

### Sharing across a branch

In `if p then f(g(h(x))) else f(g′(h(x)))`, moving `h` before the branch and sharing `f` after it are independent choices. The [four sequent terms](SonatinaExamples/Sharing.lean) pass through [`Lower.compileWith`](Backend/Evm/Lower.lean). It uses the input occurrences and exit bindings to construct [typed EVM fragments](Backend/Evm/Typed.lean). [`assemble`](Backend/Evm/Typed.lean) resolves the jumps and checks immediate widths and stack bounds.

Print the winning program’s encoded bytes, peak stack height and gas bound for each of three objectives.

```sh
lake env lean --stdin <<'EOF'
import SonatinaExamples.Sharing
open Sonatina.Examples.Sharing
#eval [bytes, worst, peak].map fun cost =>
  let a := (select cost).winner.term
  (a.bytes, a.peak, a.worst)
EOF
```

The [comparison table](ROADMAP.md#4-lower-control-transfers-to-typed-bytecode) includes both paths and two composite objectives. [`Sharing.runSelected`](SonatinaExamples/Sharing.lean) covers every ranking of the assembled pool, arbitrary calldata and storage.

### Runtime word returns

The [runtime conditional](docs/architecture/verification.md#conditional-returns-from-runtime-operands) returns a full calldata word.

```sh
lake env lean --run scripts/branch.lean bytes 1 7 263 if word0 then return word2 else return word1
lake env lean --run scripts/branch.lean gas 0 7 263 if word0 then return word2 else return word1
lake env lean --run scripts/branch.lean gas 1 7 263 if word0 then return word2 else return word2
```

The three numbers supply the flag, `word1` and `word2` at byte offsets 0, 32 and 64. The compiler routes the input occurrences to loads before the runner supplies calldata. The runs return 263, 7 and 263 respectively. The third program can skip the flag because both arms select the same occurrence.

| Runtime layout | Bytes | Gas bound on zero | Gas bound on nonzero |
| --- | ---: | ---: | ---: |
| Shared return, selected by `bytes` | 22 | 49 | 39 |
| Duplicated return, selected by `gas` | 24 | 37 | 38 |
| One load, either objective | 9 | 19 | 19 |

Lean checks the [selected program](docs/architecture/verification.md#conditional-returns-from-runtime-operands) in the local opcode model for arbitrary input words. Run `python3 scripts/check_branch_bytes.py` to exercise the emitted bytes independently.

### Literal byte returns

The [literal conditional](docs/architecture/verification.md#conditional-return-example) observes a single byte. Its only runtime input is the flag.

```sh
lake env lean --run scripts/branch.lean bytes 1 if word0 then return 263 else return 7
lake env lean --run scripts/branch.lean bytes 0 if word0 then return 42 else return 7
lake env lean --run scripts/branch.lean gas 0 if word0 then return 42 else return 7
```

The number after `bytes` or `gas` supplies the first 256-bit calldata word. The command ([`branch`](SonatinaExamples/Branch/Source.lean)) branches on a flag of type \(1 \oplus 1\) and returns a reference to one of two literals. Its caller ([`lookup`](SonatinaExamples/Branch/Source.lean)) looks up that reference. The source contract ([`Source.eval`](SonatinaExamples/Branch/Source.lean)) observes only the low byte. Since 263 and 7 have the same low byte, the optimizer ([`fold`](SonatinaExamples/Branch/Source.lean)) can remove the test for every input.

```text
Source     if word0 then return 263 else return 7
IR         case flag of left → left () | right → right ()
Caller     left ↦ 7, right ↦ 263
Optimized  return unit, with unit ↦ 7
EVM        PUSH1 7  PUSH0  MSTORE  PUSH1 32  PUSH0  RETURN
```

With 42 and 7, the test matters. Sharing the return instructions saves two bytes. Duplicating them lowers the worst-case gas bound in the local model ([`CompiledBranch.sizes`](SonatinaExamples/Checks/Branch.lean)).

| Literals | Objective | Selected layout | Bytes | Worst-case gas bound |
| --- | --- | --- | ---: | ---: |
| 263, 7 | `bytes` | Unconditional return | 8 | 16 |
| 42, 7 | `bytes` | Shared return | 20 | 46 |
| 42, 7 | `gas` | One return per arm | 22 | 35 |

All three runs return `7`. The Lean theorem ([`BranchCompiler.correct`](SonatinaExamples/Branch.lean)) covers either objective and arbitrary calldata and storage. Starting at PC zero with empty stack and memory, the local opcode model returns the source result within 16 steps and preserves storage. Parsing and execution of the serialized bytes in EVMLean remain outside the proof.

## Development and verification

Lean checks [semantic substitution and principal cut reduction](docs/architecture/sequents.md#why-substitution-preserves-the-answer) for any [`LawfulModel`](Sonatina/Sequent.lean). At a pure cut the compiler can [derive the exact producer contract](docs/architecture/verification.md#what-must-a-replacement-producer-prove) from the consumer, cover and enclosing specification. It can also [use a supplied contract](docs/architecture/verification.md#verifying-a-pure-cut) when that contract suffices. For one conditional we know [exactly when first projection permits a rewrite](docs/architecture/verification.md#what-does-a-case-require-of-both-arms).

The [prototype audit](docs/notes/prototype-audit.md) gives checked counterexamples and replay commands. The [acceptance criteria](ROADMAP.md#audit-acceptance-criteria) cover execution, resource ownership and the proof connecting an optimized command to the source.

The [0.1.0 goal](ROADMAP.md#planned-compiler-milestones) is a Stele frontend using EquiVM as a source oracle and an EVM backend checked against EVMLean. Fe is a planned production frontend.

Use `import Sonatina.Sequent` for the IR, `import Sonatina.Core` for general compiler operations and `import Backend.Evm` for the target model. Run `python3 scripts/verify.py` for the build, axiom audit, import checks and proof replay. See the [workspace guidelines](AGENTS.md) and [source and dependency references](CITATIONS.md).

## Acknowledgments and LLM disclosure

Sonatina continues work begun under EF research grant _FY24-1818_.

Current materials use LLMs to formalize the architecture under author direction. Once sufficient evidence is assembled, a hand-written formalization will be pursued to take full authorial responsibility for soundness.
