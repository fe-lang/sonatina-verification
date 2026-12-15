# Sonatina v2

Sonatina is a **verified optimizing compiler under development in Lean 4**. Our goal is production infrastructure that language and backend authors can share. The first application is compiling smart contracts to the Ethereum Virtual Machine (EVM).

The working prototype compiles a conditional through a single sequent calculus to EVM opcodes. Lean checks the result against the source semantics in a local machine model.

[Design brief](CHARTER.md#core-design-brief) · [Architecture](ARCHITECTURE.md) · [Sequent language](docs/architecture/sequents.md) · [Roadmap](ROADMAP.md) · [Run the example](#run-the-proof-of-concept)

## Why pursue a successor to the VSDG?

A programmer may already have found a good way to short-circuit a test or share work between branches. A Value State Dependence Graph (VSDG) exposes alternatives by leaving execution order open. As [Alan Lawrence points out](docs/vsdg-sequentialization.md#where-the-source-can-help), recovering the programmer’s original choice can then require an expensive search.

**Can we keep a good implementation available while searching for a better one?** We call a finite organization of a computation, together with evidence that it meets the program’s contract, a [realization](ARCHITECTURE.md#constructing-a-realization).

1. The **frontend** supplies an initial realization and establishes how it implements the source program.
2. The **optimizer** proposes alternatives and justifies each change under the program’s [observable contract](ARCHITECTURE.md#contextual-equivalence).
3. The **backend** estimates the cost of each alternative for its target and lowers the selected realization to instructions.

The [selector](Sonatina/Core/Choice.lean#L60) proves that its choice minimizes cost among the original and the supplied alternatives. Whether retaining the source realization helps us find better code within a fixed search budget is [an open empirical question](ROADMAP.md#3-test-the-sequentialization-hypothesis).

## One language for constructing and changing programs

Sonatina’s intermediate language is an **intrinsically typed sequent calculus expressed in dependent separation logic**. Its [seven rules](Sonatina/Sequent.lean#L43) follow a pattern inspired by [Schuster et al.](docs/architecture/sequents.md#sources). A producer offers a value. A consumer says what to do with it. A cut connects them to form a command.

```text
cut : (Producer A ∗ Consumer A) Γ → Command Γ
```

Following [Rouvoet](docs/architecture/sequents.md#judgments-and-rules), each judgment is a predicate over a context. **The context Γ lists the open ports.** The separating conjunction `∗` carries a witness that assigns each occurrence to one side. The [interpreter](Sonatina/Sequent.lean#L166) and [substitution algorithm](Sonatina/Sequent.lean#L101) use those same assignments.

For example, let x and y name two inputs of the same type. Changing only the [split at the pair](Sonatina/Checks/Sequent.lean#L60) changes what the continuation κ receives.

```text
⟨(x, y) | κ⟩         ⟨(y, x) | κ⟩
```

Both commands are well typed. Whether the optimizer may exchange the fields depends on what κ can observe.

| Continuation and admitted inputs | May the optimizer swap the fields? |
| --- | --- |
| Add the fields, any inputs | [Yes, addition is symmetric](Sonatina/Checks/Hole.lean#L51) |
| Return the first field, any inputs | [No, 0 and 7 distinguish the orders](Sonatina/Checks/Hole.lean#L45) |
| Any continuation, inputs known equal | [Yes, both orders give the same pair](Sonatina/Checks/Hole.lean#L67) |

[Aberlé’s dependent polynomial specifications](docs/architecture/sequents.md#execution-and-verification) let a postcondition depend on the evidence that admitted the input. Given a verified command and a hole in it, the [refill rule](Sonatina/Sequent.lean#L181) transfers verification to a replacement if the two complete commands give the same answer in every admitted environment.

Two central questions remain open. Can we derive behavioral obligations from the rules that form terms? Can we interpret those terms as [wiring diagrams](ARCHITECTURE.md#open-diagrams-and-their-interpretation) in Kondyrev and Spivak’s \(\mathrm{Int}(\mathrm{Poly}_\star)\) and prove that diagram composition agrees with substitution and execution?

## Run the proof of concept

The [example compiler](docs/architecture/verification.md#conditional-return-example) accepts a conditional that returns one of two literals. Run these commands from the repository root with [Lean 4.29.0](lean-toolchain).

```sh
lake build
lake env lean --run scripts/branch.lean bytes 1 if word0 then return 263 else return 7
lake env lean --run scripts/branch.lean bytes 0 if word0 then return 42 else return 7
lake env lean --run scripts/branch.lean gas 0 if word0 then return 42 else return 7
```

The number after `bytes` or `gas` supplies the first 256-bit calldata word. The [caller supplies a continuation](SonatinaExamples/Branch/Source.lean#L56) that chooses the first literal when that word is nonzero. The [source contract](SonatinaExamples/Branch/Source.lean#L23) observes only the low byte of the result. Since 263 and 7 have the same low byte, the [optimizer](SonatinaExamples/Branch/Source.lean#L92) can remove the test for every input.

```text
Source     if word0 then return 263 else return 7
IR         ⟨(flag, (lo, hi)) | select⟩     lo = 7, hi = 263
Optimized  ⟨lo | return⟩
EVM        PUSH1 7  PUSH0  MSTORE  PUSH1 32  PUSH0  RETURN
```

With 42 and 7, the test matters. Sharing the return instructions saves two bytes. Duplicating them lowers the worst-case gas bound in the [local model](SonatinaExamples/Checks/Branch.lean#L19).

| Literals | Objective | Selected layout | Bytes | Worst-case gas bound |
| --- | --- | --- | ---: | ---: |
| 263, 7 | `bytes` | Unconditional return | 8 | 16 |
| 42, 7 | `bytes` | Shared return | 20 | 46 |
| 42, 7 | `gas` | One return per arm | 22 | 35 |

All three runs return `7`. The [Lean theorem](SonatinaExamples/Branch.lean#L88) covers either objective and arbitrary calldata and storage. Starting at PC zero with empty stack and memory, the local opcode model returns the source result within 16 steps and preserves storage. Parsing and execution of the serialized bytes in EVMLean remain outside the proof.

## Development and verification

Lean checks that [substitution preserves typing](Sonatina/Sequent.lean#L101) and that [two tensor reductions preserve answers](Sonatina/Checks/Sequent.lean#L118). The [next IR milestone](ROADMAP.md#1-compose-verified-ir-terms) is to establish when substitution preserves behavior for arbitrary bodies under binders.

The [0.1.0 goal](ROADMAP.md#planned-compiler-milestones) is a Stele frontend using EquiVM as a source oracle and an EVM backend checked against EVMLean. Fe is a planned production frontend.

Use `import Sonatina.Sequent` for the IR, `import Sonatina.Core` for general compiler operations and `import Backend.Evm` for the target model. Run `python3 scripts/verify.py` for the build, axiom audit, import checks and proof replay. See the [workspace guidelines](AGENTS.md) and [source and dependency references](CITATIONS.md).

## Acknowledgments and LLM disclosure

Sonatina continues work begun under EF research grant _FY24-1818_.

Current materials use LLMs to formalize the architecture under author direction. Once sufficient evidence is assembled, a hand-written formalization will be pursued to take full authorial responsibility for soundness.
