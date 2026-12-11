# Sonatina v2

Lean 4 research compiler architecture revisiting Value State Dependence Graphs (VSDGs) through polynomial interfaces (`Int(Poly_★)`, `Para_×`), a dependent separation logic combining Aberlé dependent-polynomial verification with Rouvoet proof-relevant separation algebras, and Rouvoet co-contextual bytecode compilation for the EVM. Continuation of work begun under EF research grant _FY24-1818_.

## Documentation

| Document                           | Area of Concern                                                                                  |
| ---------------------------------- | ------------------------------------------------------------------------------------------------ |
| [ARCHITECTURE.md](ARCHITECTURE.md) | Compiler design, Aberlé + Rouvoet dependent separation logic, invariants, and semantic contracts |
| [ROADMAP.md](ROADMAP.md)           | Current baseline, open design gates, and build roadmap                                           |
| [AGENTS.md](AGENTS.md)             | Lean 4.29 pitfalls, verification, review workflow, and repo hygiene                              |
| [CITATIONS.md](CITATIONS.md)       | Literature bibliography and source PDF SHA-256 provenance                                        |

## Quickstart

Lean `4.29.0` is pinned in [lean-toolchain](lean-toolchain). Run `lake build` to compile active libraries (`Prelude`, `PreludeTests`, `Sonatina`, `Backend`); see [AGENTS.md](AGENTS.md) for verification gates and development rules.

## LLM Disclosure

Current materials use LLMs to formalize the architecture under author direction. Once sufficient evidence is assembled, a hand-written formalization will be pursued to take full authorial responsibility for soundness.
