# Sonatina v2 design proposal

This repository contains the design of a proposed architecture for Sonatina v2
formalized in Lean 4. The proposed architecture is a continuation of the
research pursued in _FY24-1818: Enhancing Security, Efficiency, and Robustness
of Sonatina IR Design through Formal Verification_ research grant awarded by
the Ethereum Foundation in Q4 2024.

The proposal revisits Value State Dependence Graphs (VSDGs) through polynomial
interfaces and premonoidal string diagrams. Its central problem is
sequentialization: turning program dependencies into efficient executable code
by choosing operation order, control flow, sharing, duplication, and storage.

The working hypothesis is that separating unordered dependence structure from
explicit polynomial control-flow realizations (`Int(Poly_*)` and `Para_×`) can
make sequentialization compositional and target-aware, retaining VSDG's
optimization freedom while providing systematic operations for constructing and
comparing sequential implementations.

# Libraries

## Prelude

A general-purpose constructive Lean 4 prelude for work on polynomial
interfaces, along with various standard interfaces. It is currently frozen as
the foundational library while the compiler IR architecture is redesigned.

It features a Type-valued identity, decisions, indexed data, Type-valued
relations and loops, containers as polynomial interfaces, computations and
implementations on an interface, and specifications with verified
implementations. Its declarations depend on no axiom, and its evidence
computes. See the [overview of the library](docs/API.md). The documentation
comments in the source describe each declaration.

| Library         | Role                                                                                                  | Axiom dependencies |
| --------------- | ----------------------------------------------------------------------------------------------------- | ------------------ |
| `Prelude`       | Type-valued identity, decisions, indexed data, relations, containers, and dependent evidence          | None               |
| `Prelude.Eq`    | Conversion of Lean's `Prop` equality into Type-valued identity. `import Prelude` does not include it. | None               |
| `Prelude.Axiom` | Optional function extensionality. `import Prelude` does not include it.                               | `Quot.sound`       |

## Status and archive

See [ARCHITECTURE.md](ARCHITECTURE.md) for the current three-layer design
(RVSDG + flat pure `select` → `Int(Poly_*)` + `Para_×` → EVMLean) and
milestones `M1`–`M4`.

The earlier ANF-based `Draft` / `Frontend` feasibility probe and prior design
documents (`CONCEPT.md`, `PLAN.md`, `docs/DESIGN.md`, and
`outputs/compiler-architecture.md`) are archived on the `archive/draft-anf`
branch. [NOTES.md](NOTES.md) retains the research observations (`N1`–`N8`) and
the VSDG / Stele / EVM source contracts.

## Build

Lean 4.29.0 is pinned in `lean-toolchain`.

```sh
lake build    # the Prelude and its kernel checks
```

## LLM Disclosure

The current materials use LLMs to formalize the current proof of concept under
the direction of the author. Once sufficient evidence has been produced it will
be prudent to pursue a hand-written formalization of the design, as an author
must be responsible for the correctness of the design and its formalization.
