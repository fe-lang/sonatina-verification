# Sonatina v2

Sonatina is building a **verified optimizing compiler in Lean 4** for use by language implementers. Its first production application is compiling smart contracts to the EVM. The [project charter](CHARTER.md) explains how the mathematical design and the production implementation inform each other. The project continues work begun under EF research grant _FY24-1818_.

**Current status.** The IR is under development. The runnable example below accepts one conditional expression. The [planned integrations](CHARTER.md#first-application) include a Stele frontend for testing with EquiVM, an EVM backend checked against EVMLean and a frontend for Fe.

## Run the proof of concept

```sh
lake build
lake env lean --run scripts/branch.lean bytes 1 if word0 then return 263 else return 7
```

The [parser](scripts/branch.lean#L10) reads the conditional. The number after `bytes` supplies the first calldata word for a test run. The compiler must produce code that works for **every** input. The [source contract](SonatinaExamples/Branch/Source.lean#L66) observes only the low byte of the selected literal.

```text
Source     if word0 then return 263 else return 7
IR         cut test(flag) against { zero → const(7), nonzero → const(263) }
Optimized  const(7)
EVM        PUSH1 7  PUSH0  MSTORE  PUSH1 32  PUSH0  RETURN
```

The [frontend](SonatinaExamples/Branch/Source.lean#L83) connects the test to two clauses with one cut. Both clauses return a word. Since 263 and 7 have the same low byte and the test has no effects, the [optimizer](SonatinaExamples/Branch/Source.lean#L107) can replace the entire command with one primitive. The [backend](SonatinaExamples/Branch.lean#L46) emits eight bytes with no calldata read or jump.

Change 263 to 42 and the test must stay. Both runs below select the same IR. The backend decides where to place the return instructions.

```sh
lake env lean --run scripts/branch.lean bytes 0 if word0 then return 42 else return 7
lake env lean --run scripts/branch.lean gas 0 if word0 then return 42 else return 7
```

| Objective | Return instructions | Bytes | Worst model gas bound |
| --- | --- | ---: | ---: |
| `bytes` | Shared by both arms | 20 | 46 |
| `gas` | One copy per arm | 22 | 35 |

The [driver](scripts/branch.lean) accepts decimal naturals and tests the first word modulo \(2^{256}\) for nonzero. It prints the runtime bytes and compares the source, selected IR and local opcode machine. The [execution theorem](SonatinaExamples/Branch.lean#L87) starts at the parsed conditional and covers either objective, arbitrary calldata and storage, and an empty stack and memory. It proves a one-word return and unchanged storage within 16 opcode steps. Parsing and execution of the encoded bytes by an external EVM remain unchecked.

## Reading guide

The [architecture](ARCHITECTURE.md) explains why the compiler retains a source realization alongside alternatives. A term determines its execution, [label bindings](Sonatina/Sequent/Projection.lean#L198) and verification evidence. The [conditional example](docs/architecture/verification.md#conditional-return-example) shows which parts run in the compiler. The [roadmap](ROADMAP.md) separates that path from supporting experiments.

- [What sequentialization must recover from a VSDG](docs/vsdg-sequentialization.md) examines the motivation in Lawrence's thesis.
- [Sequent syntax and cut reduction](docs/architecture/sequents.md) describes how to construct and transform an intrinsically verified command with `import Sonatina.Sequent`.
- [Binding and wiring](docs/architecture/binding.md) connects Rouvoet's interfaces to the proposed diagram language and [typed bytecode](ARCHITECTURE.md#intrinsically-typed-co-contextual-bytecode).
- [Dependent separation at the hole](ARCHITECTURE.md#dependent-separation-at-the-hole) explains the two dependencies and the proposed correspondence with wiring.
- [Sources](CITATIONS.md) identifies the papers, local editions and pinned semantics.
- [Workspace guidelines](AGENTS.md) cover library boundaries and verification.

## Build and verify

[Lean 4.29.0](lean-toolchain) is pinned. Run `lake build` to compile the active libraries and `python3 scripts/verify.py` to check the build, dependencies, axioms and proof terms.

Use `import Sonatina.Sequent` for the IR, `import Sonatina.Core` for general compiler operations and `import Backend.Evm` for the target model. The two-exit example is available separately through `import Sonatina.Checks.Store`. The build verifies the `Checks` modules separately from the public imports.

## LLM Disclosure

Current materials use LLMs to formalize the architecture under author direction. Once sufficient evidence is assembled, a hand-written formalization will be pursued to take full authorial responsibility for soundness.
